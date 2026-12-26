use super::SubsliceTransmute;

impl SubsliceTransmute {
    /// JSON operands can spell a slice as an array expression. Source
    /// annotations may already resolve to a slice type. Unwrap one layer.
    pub fn element_type<T: Copy>(
        expr: &syn::Expr,
        resolve: impl FnOnce(&syn::Expr) -> Option<T>,
        slice_element: impl FnOnce(T) -> Option<T>,
    ) -> Option<T> {
        if let syn::Expr::Array(array) = expr
            && array.elems.len() == 1
        {
            return resolve(&array.elems[0]);
        }
        let ty = resolve(expr)?;
        Some(slice_element(ty).unwrap_or(ty))
    }

    /// A matching allocation contract authorizes this destination. Otherwise
    /// preserve element identity or require nonzero layouts and unrestricted bits.
    pub fn check<T: Eq>(
        source: Option<T>,
        destination: Option<T>,
        licensed: Option<T>,
        simd_lane: impl FnOnce(&T, &T) -> bool,
        unrestricted: impl FnOnce(&T) -> bool,
        size: impl Fn(&T) -> Option<u64>,
    ) -> Option<bool> {
        let Some(dst) = destination else {
            return Some(false);
        };
        if licensed.as_ref() == Some(&dst) {
            return Some(true);
        }
        let Some(src) = source else {
            return Some(false);
        };
        if src == dst || simd_lane(&src, &dst) {
            return Some(true);
        }
        if !unrestricted(&dst) {
            return Some(false);
        }
        let widths = (size(&src)?, size(&dst)?);
        Some(widths.0 != 0 && widths.1 != 0)
    }
}

impl<T: Copy + Eq, D, R> super::SubsliceTransmuteArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: SubsliceTransmuteEvidence<T>) -> Option<bool> {
        SubsliceTransmute::check(
            Some(evidence.source),
            Some(evidence.destination),
            evidence.licensed,
            |_, _| evidence.simd_lane,
            |_| evidence.unrestricted,
            |ty| {
                if *ty == evidence.source {
                    evidence.source_size
                } else {
                    evidence.destination_size
                }
            },
        )
    }
}

/// Resolved element types, including any destination licensed by the allocation.
pub struct SubsliceTransmuteEvidence<T> {
    pub source: T,
    pub destination: T,
    pub licensed: Option<T>,
    pub simd_lane: bool,
    pub unrestricted: bool,
    pub source_size: Option<u64>,
    pub destination_size: Option<u64>,
}
