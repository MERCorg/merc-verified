/// A `for x in v.iter_mut()` loop whose only state is the iterator, followed
/// by another loop. Aeneas 69280e07e extracts the first loop so that it
/// returns the iterator's backward function, but `run` passes that result to
/// `IterMut`'s backward function as if it were the iterator itself, so the
/// generated Lean does not typecheck.
pub fn run(a: &mut Vec<usize>, b: &[usize], c: &[usize]) -> usize {
    let mut total = 0usize;

    for x in a.iter_mut() {
        *x += 1;
    }

    for &x in b {
        total += x;
    }

    for &x in c {
        total += x;
    }

    total
}
