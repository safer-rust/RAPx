use crate::compat::FxHashMap;
use rustc_hir::def_id::DefId;

#[derive(Clone, Debug)]
pub struct CallBinding {
    /// Global block ID of the caller's call site.
    pub call_block: usize,
    /// Caller arguments in callee parameter order.
    pub args: Vec<CallArg>,
    /// Caller local that receives the return value.
    pub dest_local: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallArg {
    Local(usize),
    Field { local: usize, fields: Vec<usize> },
    Literal(u128),
    Symbol(String),
    FieldOffset,
    Opaque,
}

impl CallArg {
    pub(crate) fn root_local(&self) -> Option<usize> {
        match self {
            Self::Local(local) | Self::Field { local, .. } => Some(*local),
            _ => None,
        }
    }
}

/// A prefix tree (trie) shared by single-function and inlined verification paths.
///
/// Paths in one tree share a starting block. Common prefixes are stored once,
/// so `[0, 1, 2, 5]` and `[0, 1, 2, 6]` share the nodes for `[0, 1, 2]`.
/// A [`PathNode`] with `is_path_end == true` marks the end of a stored path.
///
/// Single-function paths use local MIR block indices. Inlined paths use global
/// block IDs that can be resolved with [`Self::block_fn_of`].
#[derive(Debug, Clone)]
pub struct PathTree {
    /// Cache key for whole-CFG enumerations. Filtered and partial trees leave this unset.
    pub(super) enumerated_repeat: Option<usize>,
    /// First node shared by all stored paths, if any.
    root: Option<PathNode>,
    /// Maps each inlined callee entry to its call site and argument and return bindings.
    inline_call_mapping: FxHashMap<usize, CallBinding>,
    /// Maps global block IDs in inlined paths to (function, local MIR block index).
    inline_block_mapping: Vec<(DefId, usize)>,
    /// Whether a path, depth, or time limit cut path generation short.
    truncated: bool,
    /// Whether the loop repeat bound prevented further expansion.
    loop_bounded: bool,
    /// Whether trait dispatch was limited to the enumerated implementations.
    trait_impl_limited: bool,
}

/// A block at a particular position in a [`PathTree`].
///
/// Enumeration expands paths through SCCs into block sequences before
/// insertion, so a loop can place the same block at multiple positions.
#[derive(Debug, Clone)]
pub struct PathNode {
    /// Local MIR block index or global block ID for an inlined path.
    pub block: usize,
    /// Nodes that immediately follow this one in the stored paths.
    pub children: Vec<PathNode>,
    /// Whether a stored path ends here, even if another path continues.
    pub is_path_end: bool,
}

impl PathNode {
    fn from_path(path: &[usize]) -> Self {
        let mut node = PathNode {
            block: path[0],
            children: Vec::new(),
            is_path_end: path.len() == 1,
        };
        if path.len() > 1 {
            node.children.push(PathNode::from_path(&path[1..]));
        }
        node
    }
}

impl PathTree {
    pub fn new() -> Self {
        PathTree {
            enumerated_repeat: None,
            root: None,
            inline_call_mapping: FxHashMap::default(),
            inline_block_mapping: Vec::new(),
            truncated: false,
            loop_bounded: false,
            trait_impl_limited: false,
        }
    }

    pub fn is_truncated(&self) -> bool {
        self.truncated
    }

    pub(crate) fn is_loop_bounded(&self) -> bool {
        self.loop_bounded
    }

    pub(crate) fn mark_loop_bounded(&mut self) {
        self.loop_bounded = true;
    }

    pub fn is_trait_impl_limited(&self) -> bool {
        self.trait_impl_limited
    }

    pub fn mark_trait_impl_limited(&mut self) {
        self.trait_impl_limited = true;
    }

    pub fn mark_truncated(&mut self) {
        self.truncated = true;
    }

    pub fn is_empty(&self) -> bool {
        self.root.is_none()
    }

    pub fn filter_paths(&self, keep: impl Fn(&[usize]) -> bool) -> Self {
        let mut filtered = Self::new();
        filtered.inline_block_mapping = self.inline_block_mapping.clone();
        filtered.inline_call_mapping = self.inline_call_mapping.clone();
        filtered.truncated = self.truncated;
        filtered.loop_bounded = self.loop_bounded;
        filtered.trait_impl_limited = self.trait_impl_limited;
        for path in self.to_vecs() {
            if keep(&path) {
                filtered.insert(&path);
            }
        }
        filtered
    }

    pub fn root(&self) -> Option<&PathNode> {
        self.root.as_ref()
    }

    /// Set function ownership and callsite metadata for composed paths.
    pub fn set_block_metadata(
        &mut self,
        blocks: Vec<(DefId, usize)>,
        calls: FxHashMap<usize, CallBinding>,
    ) {
        self.inline_block_mapping = blocks;
        self.inline_call_mapping = calls;
    }

    /// Resolve `block` to `(def_id, local_index)`, or `None` for single-function
    /// trees (where `block` is already a local index of the single function).
    pub fn block_fn_of(&self, block: usize) -> Option<(DefId, usize)> {
        self.inline_block_mapping.get(block).copied()
    }

    /// All `(def_id, local_index)` entries, indexed by global block number.
    pub fn block_fns(&self) -> &[(DefId, usize)] {
        &self.inline_block_mapping
    }

    /// Call site and bindings for a callee entry block.
    pub fn call_binding(&self, entry: usize) -> Option<&CallBinding> {
        self.inline_call_mapping.get(&entry)
    }

    /// Parent entry block of a callee entry block.
    pub fn call_parent_entry(&self, entry: usize) -> Option<usize> {
        let call_block = self.call_binding(entry)?.call_block;
        let (_, local_block) = self.block_fn_of(call_block)?;
        Some(call_block - local_block)
    }

    /// Whether the edge connects a call site to its inlined callee entry.
    pub fn is_inlined_call_edge(&self, call_block: usize, entry: usize) -> bool {
        self.call_binding(entry)
            .is_some_and(|binding| binding.call_block == call_block)
    }

    /// Insert a path into the tree. Returns `true` if the path was
    /// newly added (not already present as a terminal path).
    pub fn insert(&mut self, path: &[usize]) -> bool {
        if path.is_empty() {
            return false;
        }

        match &mut self.root {
            None => {
                self.root = Some(PathNode::from_path(path));
                true
            }
            Some(root) => {
                if root.block != path[0] {
                    return false;
                }
                Self::insert_into(root, &path[1..])
            }
        }
    }

    fn insert_into(node: &mut PathNode, suffix: &[usize]) -> bool {
        if suffix.is_empty() {
            if node.is_path_end {
                return false;
            }
            node.is_path_end = true;
            return true;
        }

        let target = suffix[0];
        for child in &mut node.children {
            if child.block == target {
                return Self::insert_into(child, &suffix[1..]);
            }
        }

        node.children.push(PathNode::from_path(suffix));
        true
    }

    /// Check whether the given path exists as a complete path in the tree.
    pub fn contains(&self, path: &[usize]) -> bool {
        let mut node = match self.root.as_ref() {
            Some(n) => n,
            None => return false,
        };
        if node.block != path[0] {
            return false;
        }
        for &block in &path[1..] {
            node = match node.children.iter().find(|c| c.block == block) {
                Some(n) => n,
                None => return false,
            };
        }
        node.is_path_end
    }

    /// Enumerate all paths as owned `Vec<usize>`.
    pub fn iter(&self) -> PathTreeIter<'_> {
        PathTreeIter {
            stack: self
                .root
                .as_ref()
                .map(|r| vec![(r, vec![r.block])])
                .unwrap_or_default(),
        }
    }

    /// Collect all paths into a flat `Vec<Vec<usize>>`.
    pub fn to_vecs(&self) -> Vec<Vec<usize>> {
        self.iter().collect()
    }

    /// Walk the tree and call `f` with each unique prefix that ends at
    /// `target_block`. The walk stops at `target_block` (does not recurse
    /// into its children), so the callback receives the path from the root
    /// up to and including `target_block`.
    ///
    /// Returns `Some(())` if the walk completed, or `None` if `f` returned
    /// `false` to request early termination.
    pub fn walk_prefixes<F>(&self, target_block: usize, f: &mut F) -> Option<()>
    where
        F: FnMut(&[usize]) -> bool,
    {
        let Some(root) = self.root.as_ref() else {
            return Some(());
        };
        let mut path = Vec::new();
        Self::walk_prefixes_impl(root, &mut path, target_block, false, f)
    }

    /// Build a subtree holding only the prefixes that end at `target_block`,
    /// preserving the block-function and inlining metadata so a sliced subtree
    /// still resolves inlined-callee blocks.
    pub fn subtree_to(&self, target_block: usize) -> PathTree {
        let mut sub = PathTree::new();
        sub.inline_block_mapping = self.inline_block_mapping.clone();
        sub.inline_call_mapping = self.inline_call_mapping.clone();
        sub.truncated = self.truncated;
        sub.loop_bounded = self.loop_bounded;
        sub.trait_impl_limited = self.trait_impl_limited;
        let _ = self.walk_prefixes(target_block, &mut |prefix| {
            sub.insert(prefix);
            true
        });
        sub
    }

    /// Like [`Self::walk_prefixes`] but continues past the target block into
    /// children, finding ALL occurrences (e.g. multiple iterations of the
    /// same checkpoint block in a loop).
    pub fn walk_all_prefixes<F>(&self, target_block: usize, f: &mut F) -> Option<()>
    where
        F: FnMut(&[usize]) -> bool,
    {
        let Some(root) = self.root.as_ref() else {
            return Some(());
        };
        let mut path = Vec::new();
        Self::walk_prefixes_impl(root, &mut path, target_block, true, f)
    }

    fn walk_prefixes_impl<F>(
        node: &PathNode,
        path: &mut Vec<usize>,
        target_block: usize,
        continue_past_target: bool,
        f: &mut F,
    ) -> Option<()>
    where
        F: FnMut(&[usize]) -> bool,
    {
        path.push(node.block);
        if node.block == target_block {
            let cont = f(path);
            if !cont {
                path.pop();
                return None;
            }
            if !continue_past_target {
                path.pop();
                return Some(());
            }
        }
        for child in &node.children {
            Self::walk_prefixes_impl(child, path, target_block, continue_past_target, f)?;
        }
        path.pop();
        Some(())
    }
}

impl Default for PathTree {
    fn default() -> Self {
        Self::new()
    }
}

/// DFS iterator over all complete paths in a [`PathTree`].
///
/// Yields each path as an owned `Vec<usize>`.  Internal nodes (where
/// `is_path_end == false`) are skipped; only terminal path nodes are
/// emitted.
pub struct PathTreeIter<'a> {
    stack: Vec<(&'a PathNode, Vec<usize>)>,
}

impl<'a> Iterator for PathTreeIter<'a> {
    type Item = Vec<usize>;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let (node, path) = self.stack.pop()?;
            for child in node.children.iter().rev() {
                let mut child_path = path.clone();
                child_path.push(child.block);
                self.stack.push((child, child_path));
            }
            if node.is_path_end {
                return Some(path);
            }
        }
    }
}
