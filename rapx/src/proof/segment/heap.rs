//! Concrete nodes on either side of an untouched interval.
use super::binding::{Relation, Segment};
use crate::{compat::FxHashMap, limit::PATH_LIMIT};
pub(super) const NULL: usize = 0;
pub(super) type Fields = FxHashMap<usize, usize>;

pub(super) struct Heap {
    pub(super) owner: Fields,
    nodes: Vec<Option<Fields>>,
    // An arbitrary number of nodes may lie between left and left + 1.
    cut: Option<usize>,
    expand: Option<Side>,
}

#[derive(Clone, Copy)]
enum Side {
    Left,
    Right,
}

impl Heap {
    pub(super) fn allocate(&mut self, fields: Fields) -> usize {
        self.nodes.push(Some(fields));
        self.nodes.len() - 1
    }

    pub(super) fn live(&self, i: usize) -> Option<()> {
        self.nodes.get(i)?.as_ref().map(|_| ())
    }

    fn new(shape: &Segment, n: usize, cut: Option<usize>) -> Self {
        let mut owner = Fields::default();
        owner.insert(shape.root, usize::from(n != 0));
        if let Some(tail) = shape.tail {
            owner.insert(tail, n);
        }
        let mut nodes = vec![None];
        for i in 1..=n {
            nodes.push(Some(
                shape
                    .fields
                    .iter()
                    .map(|(&f, r)| {
                        (
                            f,
                            match r {
                                Relation::Next if i < n => i + 1,
                                Relation::Previous => i - 1,
                                Relation::Current => i,
                                _ => NULL,
                            },
                        )
                    })
                    .collect(),
            ));
        }
        Self {
            owner,
            nodes,
            cut,
            expand: None,
        }
    }

    pub(super) fn edge(
        &mut self,
        i: usize,
        field: usize,
        relation: Relation,
    ) -> Option<&mut usize> {
        if let Some(left) = self.cut {
            if i == left && relation == Relation::Next {
                self.expand = Some(Side::Left);
                return None;
            }
            if i == left + 1 && relation == Relation::Previous {
                self.expand = Some(Side::Right);
                return None;
            }
        }
        self.nodes.get_mut(i)?.as_mut()?.get_mut(&field)
    }

    pub(super) fn release(&mut self, i: usize) -> Option<()> {
        if let Some(left) = self.cut
            && (i == left || i == left + 1)
        {
            self.expand = Some(if i == left { Side::Left } else { Side::Right });
            return None;
        }
        self.nodes.get_mut(i)?.take()?;
        Some(())
    }

    // Only this check can cross the opaque interval. Neither boundary
    // address nor its link into the interval could have been invalidated.
    pub(super) fn valid(&self, shape: &Segment) -> bool {
        let mut current = self.owner[&shape.root];
        let mut previous = NULL;
        for _ in 0..self.nodes.len() {
            if current == NULL {
                return shape.tail.is_none_or(|tail| self.owner[&tail] == previous);
            }
            let Some(fields) = &self.nodes[current] else {
                return false;
            };
            for (field, relation) in &shape.fields {
                let expected = match relation {
                    Relation::Next => continue,
                    Relation::Previous => previous,
                    Relation::Current => current,
                    Relation::Null => NULL,
                };
                if fields[field] != expected {
                    return false;
                }
            }
            previous = current;
            current = fields[&shape.successor];
        }
        false
    }
}

pub(super) fn unfold(shape: &Segment, nonempty: bool, check: impl Fn(&mut Heap) -> bool) -> bool {
    // Separate empty and singleton cases. Each requested expansion splits
    // the remaining lengths into exactly n and at least n+1.
    let mut left = 1;
    for n in usize::from(nonempty)..PATH_LIMIT {
        if n >= 2 {
            let mut heap = Heap::new(shape, n, Some(left));
            if check(&mut heap) {
                return true;
            }
            match heap.expand {
                Some(Side::Left) => left += 1,
                Some(Side::Right) => (),
                None => return false,
            }
        }
        if !check(&mut Heap::new(shape, n, None)) {
            return false;
        }
    }
    false
}
