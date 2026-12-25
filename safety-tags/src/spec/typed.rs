use super::Typed;

impl Typed {
    /// Direct evidence for `Typed(p, T)`. A sequence view checks its element
    /// type. A recorded write applies only at the initialized object's base.
    /// A mismatch here leaves field projections and conversions to the host.
    pub fn direct<T: Eq>(
        stored: T,
        expected: T,
        sequence_element: Option<T>,
        initialized_write: Option<T>,
    ) -> bool {
        stored == expected
            || sequence_element.as_ref() == Some(&stored)
            || initialized_write.as_ref() == Some(&expected)
    }

    /// A write to the object base is evidence only for the initialized object
    /// itself. An unknown offset cannot establish a match.
    pub fn written_at_base<T>(
        initialized: bool,
        offset: Option<u64>,
        written: Option<T>,
    ) -> Option<T> {
        if initialized && offset == Some(0) {
            written
        } else {
            None
        }
    }
}
