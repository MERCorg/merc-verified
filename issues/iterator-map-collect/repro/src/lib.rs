/// `.map(f).collect()` needs a *reified* `Iterator` instance for the `Map<I,
/// F>` adapter type - the Lean backend's `Iterator` structure only models
/// `next`/`step_by`/`enumerate`/`take`, not `map`/`collect`.
pub fn run(v: &[i32]) -> Vec<i32> {
    v.iter().map(|x| x + 1).collect()
}
