use std::marker::PhantomData;

/// A struct that owns no borrowed data - the lifetime parameter exists purely
/// as an API-level marker (this mirrors `IncomingTransitions<'a>` in the real
/// `merc_lts` crate, whose fields are all owned `ByteCompressedVec`s with no
/// actual borrow retained past construction).
pub struct Tagged<'a> {
    pub value: usize,
    _marker: PhantomData<&'a ()>,
}

impl<'a> Tagged<'a> {
    pub fn new(value: usize) -> Self {
        Tagged { value, _marker: PhantomData }
    }
}
