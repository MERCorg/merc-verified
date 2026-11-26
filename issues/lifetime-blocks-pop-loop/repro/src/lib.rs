use typesdep::Tagged;

/// `_tagged` is never read. Its mere presence as a parameter breaks
/// translation of the `while let Some(_) = worklist.pop()` loop below -
/// with an "Could not match the contexts" error - as long as `Tagged` is
/// defined in a *different* crate than this function. Any of the following
/// makes the same loop translate fine:
///   - removing the `_tagged` parameter entirely,
///   - moving `Tagged`'s definition into this crate,
///   - dropping `Tagged`'s lifetime parameter (see `typesdep-fixed/` for the
///     copy used to confirm the fix that was actually applied upstream).
pub fn run(_tagged: &Tagged, worklist: &mut Vec<usize>) {
    while let Some(_x) = worklist.pop() {}
}
