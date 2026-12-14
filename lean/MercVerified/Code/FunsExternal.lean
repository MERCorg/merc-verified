module
public import Aeneas
public import MercVerified.Code.Types
public import Mathlib.SetTheory.Cardinal.Order
import all Aeneas.Std.Scalar.EqOrd
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open verified

/-! # External functions: models

The functions that Aeneas leaves opaque (`FunsExternal_Template.lean`, generated) are declared
here as *models*: definitions that follow the Rust source they cite. A model is part of the
trusted statement: it is reviewed against its Rust source (`spec-review` skill, item 8), and
proofs use only the theorems stated about it, never its definition. Where Rust leaves a result
unspecified, the model does not fix it either (the sorts return *some* sorted permutation). A
Rust panic is `fail .panic`; allocation failure is excluded. -/

namespace MercVerified.Model

/-- Rust's slice equality (`core/src/slice/cmp.rs`, `SlicePartialEq::equal`) after the lengths
agree: elementwise `==`, stopping at the first `false`. -/
def listEqM {α β : Type} (eq : α → β → Result Bool) : List α → List β → Result Bool
  | a :: xs, b :: ys => do
    let r ← eq a b
    if r then listEqM eq xs ys else ok false
  | [], [] => ok true
  | _, _ => ok false

/-- Rust's slice equality: `false` when the lengths differ, else `listEqM`. -/
def sliceEq {α β : Type} (eq : α → β → Result Bool) (l : List α) (l' : List β) : Result Bool :=
  if l.length = l'.length then listEqM eq l l' else ok false

/-- Rust's lexicographic slice order (`core/src/slice/cmp.rs`, `SliceOrd::compare`): the first
elementwise `cmp` that is not `Equal`, else the order of the lengths. -/
def listCmpM {α : Type} (cmp : α → α → Result Ordering) : List α → List α → Result Ordering
  | a :: xs, b :: ys => do
    let o ← cmp a b
    if o = Ordering.eq then listCmpM cmp xs ys else ok o
  | [], [] => ok Ordering.eq
  | [], _ :: _ => ok Ordering.lt
  | _ :: _, [] => ok Ordering.gt

/-- `r` is a strict weak order on the elements of `l`: asymmetric and negatively transitive. This
is what Rust's sorts require of the `lt` they call (`core/src/slice/sort`); for any other
comparison they may panic or return an unspecified permutation. -/
def StrictWeakOn {T : Type} (r : T → T → Bool) (l : List T) : Prop :=
  (∀ a ∈ l, ∀ b ∈ l, r a b = true → r b a = false) ∧
  (∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, r b a = false → r c b = false → r c a = false)

/-- When `lt` computes a strict weak order on the elements, a permutation sorted by it exists
(`List.mergeSort`). -/
theorem sorted_exists {T : Type} (lt : T → T → Result Bool) (l : List T)
    (h : ∃ r : T → T → Bool, (∀ a ∈ l, ∀ b ∈ l, lt a b = ok (r a b)) ∧ StrictWeakOn r l) :
    ∃ l' : List T, l'.Perm l ∧ l'.Pairwise (fun a b => lt b a = ok false) := by
  obtain ⟨r, hr, hasym, hneg⟩ := h
  let le : {x // x ∈ l} → {x // x ∈ l} → Bool := fun a b => !r b.1 a.1
  have htrans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, Bool.not_eq_true'] at hab hbc ⊢
    exact hneg a.1 a.2 b.1 b.2 c.1 c.2 hab hbc
  have htotal : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, Bool.not_eq_true']
    cases h1 : r b.1 a.1
    · exact Or.inl rfl
    · exact Or.inr (hasym b.1 b.2 a.1 a.2 h1)
  refine ⟨(l.attach.mergeSort le).map Subtype.val, ?_, ?_⟩
  · have := ((List.mergeSort_perm l.attach le).map Subtype.val)
    simpa using this
  · rw [List.pairwise_map]
    refine (List.pairwise_mergeSort htrans htotal l.attach).imp_of_mem ?_
    intro a b _ _ hab
    simp only [le, Bool.not_eq_true'] at hab
    rw [hr b.1 b.2 a.1 a.2, hab]

open Classical in
/-- Rust's unstable sorts, for the comparison `lt` they call: if `lt` never fails on the
elements and is a strict weak order there, some permutation of the elements sorted by `lt` (no
element is less than one before it); which one is unspecified, as in Rust. Otherwise a panic
(Rust may also return an unspecified permutation then; the model takes the panic). -/
noncomputable def sortModel {T : Type} (lt : T → T → Result Bool) (s : Slice T) :
    Result (Slice T) :=
  if h : ∃ r : T → T → Bool, (∀ a ∈ s.val, ∀ b ∈ s.val, lt a b = ok (r a b)) ∧
      StrictWeakOn r s.val then
    ok (Slice.from (Classical.choose (sorted_exists lt s.val h))
      (by rw [(Classical.choose_spec (sorted_exists lt s.val h)).1.length_eq]; exact s.property))
  else fail .panic

/-! ### Terms and rules -/

/-- An unspecified linear order on data expressions. merc compares terms by their address in the
term pool (the derived `Ord` of `ATerm`); the model only knows that this is a linear order whose
equality is equality of terms, and takes one chosen by the well-ordering theorem. -/
noncomputable def exprOrder : LinearOrder merc_data.data_expression.inner.DataExpression :=
  @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)

/-- merc's `Ord::cmp` on data expressions: the comparison of `exprOrder`. -/
noncomputable def exprCmp (a b : merc_data.data_expression.inner.DataExpression) : Ordering :=
  @compare _ exprOrder.toOrd a b

/-- Rust's `Ord` on `bool`: `false < true`. -/
def boolCmp (a b : Bool) : Ordering := compare a.toNat b.toNat

/-- The derived `Ord` on `Condition` (`rewrite_specification.rs:91`): lexicographic on `lhs`,
`rhs`, `equality`. -/
noncomputable def conditionCmp (a b : merc_sabre.rewrite_specification.Condition) : Ordering :=
  compareLex (fun a b : merc_sabre.rewrite_specification.Condition => exprCmp a.lhs b.lhs)
    (compareLex (fun a b : merc_sabre.rewrite_specification.Condition => exprCmp a.rhs b.rhs)
      (fun a b : merc_sabre.rewrite_specification.Condition => boolCmp a.equality b.equality)) a b

/-- The derived `Ord` on `Rule` (`rewrite_specification.rs:106`): lexicographic on `conditions`
(the slice order, `List.compareLex`), `lhs`, `rhs`. -/
noncomputable def ruleCmp (a b : merc_sabre.rewrite_specification.Rule) : Ordering :=
  compareLex
    (fun a b : merc_sabre.rewrite_specification.Rule =>
      List.compareLex conditionCmp a.conditions.val b.conditions.val)
    (compareLex (fun a b : merc_sabre.rewrite_specification.Rule => exprCmp a.lhs b.lhs)
      (fun a b : merc_sabre.rewrite_specification.Rule => exprCmp a.rhs b.rhs)) a b

end MercVerified.Model

deriving instance DecidableEq for merc_sabre.rewrite_specification.Condition
deriving instance DecidableEq for merc_sabre.rewrite_specification.Rule

open MercVerified.Model

namespace MercVerified.Model

/-- The little-endian bytes of a `usize` (`usize::to_le_bytes`). -/
def usizeBytes (x : Std.Usize) : List Std.U8 := x.bv.toLEBytes.map UScalar.mk

/-- The hash value of an `FxHasher` that has been fed `bytes`: some function of them, not
specified (the model never uses hash values). -/
noncomputable def fxFinish : List Std.U8 → Std.U64 := Classical.choice ⟨fun _ => 0#u64⟩

/-- `make_hash` (hashbrown `map.rs`): a fresh hasher of the `BuildHasher`, fed `x`, finished. -/
def makeHash {Q S H : Type} (hq : core.hash.Hash Q) (bh : verified.core.hash.BuildHasher S H)
    (s : S) (x : Q) : Result Std.U64 := do
  let h ← bh.build_hasher s
  let h1 ← hq.hash bh.HasherInst x h
  bh.HasherInst.finish h1

/-- The first entry whose key the query equals: `q == k.borrow()` (hashbrown's
`equivalent_key`). hashbrown compares only keys in the probed buckets; with a lawful `Eq` and a
`Hash` that is a function of the value this finds the same entry. -/
def findEntry {K V Q : Type} (br : core.borrow.Borrow K Q) (eqQ : core.cmp.Eq Q) (q : Q) :
    List (K × V) → Result (Option (K × V))
  | [] => ok none
  | (k, v) :: es => do
    let kb ← br.borrow k
    let b ← eqQ.partialEqInst.eq q kb
    if b then ok (some (k, v)) else findEntry br eqQ q es

/-- Whether an element equals the query (`findEntry` for sets). -/
def findElem {T Q : Type} (br : core.borrow.Borrow T Q) (eqQ : core.cmp.Eq Q) (q : Q) :
    List T → Result Bool
  | [] => ok false
  | x :: xs => do
    let xb ← br.borrow x
    let b ← eqQ.partialEqInst.eq q xb
    if b then ok true else findElem br eqQ q xs

/-- `insert` on the entries: replaces the value of the first entry whose key equals `k`, keeping
that entry's key (hashbrown does not replace the key), or appends `(k, v)`; returns the old
value. -/
def insertEntry {K V : Type} (eqK : core.cmp.Eq K) (k : K) (v : V) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => ok (none, [(k, v)])
  | (k', v') :: es => do
    let b ← eqK.partialEqInst.eq k k'
    if b then ok (some v', (k', v) :: es)
    else do
      let (o, es') ← insertEntry eqK k v es
      ok (o, (k', v') :: es')

end MercVerified.Model

namespace MercVerified.Model

/-- The loop of `Vec::dedup_by` after the first element (`alloc/src/vec/mod.rs`): `last` is the last
element kept; the next element `y` is dropped when `same_bucket(y, last)`, i.e. `y == last`. -/
def dedupFrom {T : Type} (eq : T → T → Result Bool) (last : T) : List T → Result (List T)
  | [] => ok [last]
  | y :: ys => do
    let b ← eq y last
    if b then dedupFrom eq last ys
    else do
      let r ← dedupFrom eq y ys
      ok (last :: r)

/-- `Vec::dedup_by(|a, b| a == b)` on the elements. -/
def dedupM {T : Type} (eq : T → T → Result Bool) : List T → Result (List T)
  | [] => ok []
  | x :: xs => dedupFrom eq x xs

/-- `k` calls of an `FnMut()` closure, the state threaded from call to call
(`iter::repeat_with(f).take(k)`). -/
def callN {T F : Type} (I : core.ops.function.FnMut F Unit T) : ℕ → F → Result (List T)
  | 0, _ => ok []
  | k + 1, f => do
    let (x, f') ← I.call_mut f ()
    let xs ← callN I k f'
    ok (x :: xs)

theorem exists_ok_of_wp {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = ok v ∧ p v := by
  obtain ⟨r, hr, h⟩ : ∃ r, m = r ∧ WP.spec r p := ⟨_, rfl, h⟩
  cases r <;> simp only [WP.spec_ok, WP.spec_vis, WP.spec_div] at h
  exact ⟨_, hr, h⟩

theorem callN_ok {T F : Type} (I : core.ops.function.FnMut F Unit T)
    (hf : ∀ f, ∃ r, I.call_mut f () = ok r) : ∀ k f, ∃ xs, callN I k f = ok xs ∧ xs.length = k
  | 0, f => ⟨[], rfl, rfl⟩
  | k + 1, f => by
    obtain ⟨⟨x, f'⟩, hx⟩ := hf f
    obtain ⟨xs, hxs, hl⟩ := callN_ok I hf k f'
    exact ⟨x :: xs, by simp [callN, hx, hxs], by simp [hl]⟩

theorem dedupFrom_spec {T : Type} (eq : T → T → Result Bool)
    (hEq : ∀ a b, ∃ r, eq a b = ok r ∧ (r = true ↔ a = b)) :
    ∀ (xs : List T) (last : T), ∃ r, dedupFrom eq last xs = ok r ∧
      (∀ x, x ∈ r ↔ x ∈ last :: xs) ∧ r.Sublist (last :: xs) ∧
      List.IsChain (fun a b => a ≠ b) r ∧ r.head? = some last
  | [], last => ⟨[last], rfl, by simp, List.Sublist.refl _, List.isChain_singleton _, rfl⟩
  | y :: ys, last => by
    obtain ⟨b, hb, hbi⟩ := hEq y last
    cases b
    · have hne : y ≠ last := fun e => by simpa using hbi.2 e
      obtain ⟨r, hr, hm, hs, hc, hh⟩ := dedupFrom_spec eq hEq ys y
      refine ⟨last :: r, by simp [dedupFrom, hb, hr], fun x => ?_, hs.cons_cons _, ?_, rfl⟩
      · simp only [List.mem_cons, hm]
      · cases r with
        | nil => simp at hh
        | cons a t =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          exact List.IsChain.cons_cons (Ne.symm hne) hc
    · have he : y = last := hbi.1 rfl
      subst he
      obtain ⟨r, hr, hm, hs, hc, hh⟩ := dedupFrom_spec eq hEq ys y
      refine ⟨r, by simp [dedupFrom, hb, hr], fun x => ?_, ?_, hc, hh⟩
      · simp only [hm, List.mem_cons]; tauto
      · exact hs.trans ((List.sublist_cons_self _ _).cons_cons _)

end MercVerified.Model

namespace MercVerified.Model

/-- `bytes` with its first `min(len, usize::BITS / 8)` bytes replaced by the little-endian bytes of
`x` (`CompressedEntry::to_bytes` for `usize`). -/
def usizeToBytes (x : Std.Usize) (bytes : List Std.U8) : List Std.U8 :=
  bytes.mapIdx fun i b => if h : i < (usizeBytes x).length then (usizeBytes x)[i] else b

/-- The `usize` whose little-endian bytes are the first `usize::BITS / 8` of `bytes`, padded with
zeros (`CompressedEntry::from_bytes` for `usize`; merc reads them into a `[u8; 8]`, a 64-bit
platform). -/
def usizeFromBytes (bytes : List Std.U8) : Std.Usize :=
  ⟨(BitVec.fromLEBytes ((List.range 8).map fun i =>
    if i < System.Platform.numBits / 8 then (bytes.getD i 0#u8).bv else 0)).setWidth _⟩

/-- Exact consistency predicate checked by `BlockPartition::assert_consistent`
(`3rd-party/merc/crates/transition_systems/reduction/src/block_partition.rs`, lines 953–998)
in debug builds, including every `debug_assert!` and slice/vector bounds panic:
1. Every block `b` in `p.blocks` has `b.begin < b.end`, `b.begin ≤ b.marked_split`,
   `b.marked_split ≤ b.end`, and `b.end ≤ p.elements.len`.
2. Every element `p.elements[i]` visited across all blocks has `index < p.elements.len`, and no
   two distinct visits `(j, i₁)` and `(k, i₂)` yield the same `index` (`!marked[element]`).
3. Every `e < p.elements.len` is visited in some block (`!marked.contains(&false)`).
4. For every `e < p.element_to_block.len`, `bi := p.element_to_block[e].index < p.blocks.len`,
   some position `i ∈ [p.blocks[bi].begin, p.blocks[bi].end)` has `p.elements[i].index = e`,
   `e < p.element_offset.len`, and `off := p.element_offset[e] < p.elements.len` has
   `p.elements[off].index = e`. -/
def BlockPartitionConsistent (p : merc_reduction.block_partition.BlockPartition) : Prop :=
  (∀ b ∈ p.blocks.val,
    b.begin.val < b.«end».val ∧
    b.begin.val ≤ b.marked_split.val ∧
    b.marked_split.val ≤ b.«end».val ∧
    b.«end».val ≤ p.elements.val.length) ∧
  (∀ j (hj : j < p.blocks.val.length) i (hi : i < p.elements.val.length),
    (p.blocks.val[j]'hj).begin.val ≤ i → i < (p.blocks.val[j]'hj).«end».val →
    (p.elements.val[i]'hi).index.val < p.elements.val.length) ∧
  (∀ j k (hj : j < p.blocks.val.length) (hk : k < p.blocks.val.length)
    i₁ i₂ (hi₁ : i₁ < p.elements.val.length) (hi₂ : i₂ < p.elements.val.length),
    (p.blocks.val[j]'hj).begin.val ≤ i₁ → i₁ < (p.blocks.val[j]'hj).«end».val →
    (p.blocks.val[k]'hk).begin.val ≤ i₂ → i₂ < (p.blocks.val[k]'hk).«end».val →
    (p.elements.val[i₁]'hi₁).index.val = (p.elements.val[i₂]'hi₂).index.val →
    j = k ∧ i₁ = i₂) ∧
  (∀ e < p.elements.val.length,
    ∃ j, ∃ (hj : j < p.blocks.val.length),
      ∃ i, ∃ (hi : i < p.elements.val.length),
        (p.blocks.val[j]'hj).begin.val ≤ i ∧ i < (p.blocks.val[j]'hj).«end».val ∧
        (p.elements.val[i]'hi).index.val = e) ∧
  (∀ e (he : e < p.element_to_block.val.length),
    ∃ (hbi : (p.element_to_block.val[e]'he).index.val < p.blocks.val.length),
      (∃ i, ∃ (hi : i < p.elements.val.length),
        (p.blocks.val[(p.element_to_block.val[e]'he).index.val]'hbi).begin.val ≤ i ∧
        i < (p.blocks.val[(p.element_to_block.val[e]'he).index.val]'hbi).«end».val ∧
        (p.elements.val[i]'hi).index.val = e) ∧
      ∃ (heo : e < p.element_offset.val.length),
        ∃ (hoff : (p.element_offset.val[e]'heo).val < p.elements.val.length),
          (p.elements.val[(p.element_offset.val[e]'heo).val]'hoff).index.val = e)

end MercVerified.Model

/-- [core::hash::impls::{impl core::hash::Hash for usize}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<usize>}::hash]
    Visibility: public
    Model: `state.write_usize(*self)`, i.e. `write` of the little-endian bytes (the default `Hasher::write_usize`; `FxHasher` overrides it, which changes only the hash value, which the model leaves unspecified). The `else` branch is unreachable (8 bytes at most). -/
@[rust_fun "core::hash::impls::{core::hash::Hash<usize>}::hash"]
def Usize.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) (x : Std.Usize) (h : H) : Result H :=
  if hb : (MercVerified.Model.usizeBytes x).length ≤ Std.Usize.max then
    HasherInst.write h (Slice.from (MercVerified.Model.usizeBytes x) hb)
  else fail .panic

/-- [core::hash::impls::{impl core::hash::Hash for (T, B)}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 894:20-894:60; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 919:4-919:28
    Name pattern: [core::hash::impls::{core::hash::Hash<(@T, @B)>}::hash]
    Visibility: public
    Model: hashes both components in turn (`core/src/hash/mod.rs`, `impl_hash_tuple!`). -/
@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B)>}::hash"]
def Pair.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {S : Type _} (HashInst : core.hash.Hash T)
  (HashInst1 : core.hash.Hash B) (HasherInst : core.hash.Hasher S) (x : T × B) (s : S) :
  Result S := do
  let s1 ← HashInst.hash HasherInst x.1 s
  HashInst1.hash HasherInst x.2 s1

/-- [core::slice::{[T]}::sort_unstable]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 3164:4-3166:15
    Name pattern: [core::slice::{[@T]}::sort_unstable]
    Visibility: public
    Model: `sortModel` of `T::lt` (`core/src/slice/mod.rs`, `sort_unstable` calls `sort::unstable::sort(self, &mut T::lt)`). -/
@[rust_fun "core::slice::{[@T]}::sort_unstable"]
noncomputable def core.slice.Slice.sort_unstable
  {T : Type} (cmpOrdInst : core.cmp.Ord T) (s : Slice T) : Result (Slice T) :=
  sortModel cmpOrdInst.partialOrdInst.lt s

/-- [core::slice::{[T]}::sort_unstable_by]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 3219:4-3221:37
    Name pattern: [core::slice::{[@T]}::sort_unstable_by]
    Visibility: public
    Model: `sortModel` of `compare(a, b) == Less` (`sort_unstable_by`). The closure state is not threaded (Aeneas returns none); merc passes stateless closures. -/
@[rust_fun "core::slice::{[@T]}::sort_unstable_by"]
noncomputable def core.slice.Slice.sort_unstable_by
  {T : Type} {F : Type _} (opsfunctionFnMutFPairShared0TSharedTOrderingInst :
  core.ops.function.FnMut F (T × T) Ordering) (s : Slice T) (f : F) : Result (Slice T) :=
  sortModel (fun a b => do
    let r ← opsfunctionFnMutFPairShared0TSharedTOrderingInst.call_mut f (a, b)
    ok (decide (r.1 = Ordering.lt))) s

/-- [core::slice::{[T]}::sort_unstable_by_key]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 3271:4-3274:15
    Name pattern: [core::slice::{[@T]}::sort_unstable_by_key]
    Visibility: public
    Model: `sortModel` of `f(a).lt(&f(b))` (`sort_unstable_by_key`), the key recomputed per comparison. -/
@[rust_fun "core::slice::{[@T]}::sort_unstable_by_key"]
noncomputable def core.slice.Slice.sort_unstable_by_key
  {T : Type} {K : Type _} {F : Type _} (opsfunctionFnMutFTupleShared0TKInst :
  core.ops.function.FnMut F T K) (cmpOrdInst : core.cmp.Ord K) (s : Slice T) (f : F) :
  Result (Slice T) :=
  sortModel (fun a b => do
    let ka ← opsfunctionFnMutFTupleShared0TKInst.call_mut f a
    let kb ← opsfunctionFnMutFTupleShared0TKInst.call_mut f b
    cmpOrdInst.partialOrdInst.lt ka.1 kb.1) s

/-- [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::ne]:
    Source: '/rustc/library/core/src/tuple.rs', lines 34:16-34:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 231:0-231:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::ne]
    Visibility: public
    Model: `core/src/tuple.rs`, `ne` is `self.0 != other.0 || self.1 != other.1`. -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::ne"]
def Pair.Insts.CoreCmpPartialEqPair.ne
  {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) (x y : U × T) : Result Bool := do
  let b ← cmpPartialEqInst.ne x.1 y.1
  if b then ok true else cmpPartialEqInst1.ne x.2 y.2

/-- [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 231:0-231:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq]
    Visibility: public
    Model: `core/src/tuple.rs`, `eq` is `self.0 == other.0 && self.1 == other.1`. -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
def Pair.Insts.CoreCmpPartialEqPair.eq
  {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) (x y : U × T) : Result Bool := do
  let b ← cmpPartialEqInst.eq x.1 y.1
  if b then cmpPartialEqInst1.eq x.2 y.2 else ok false

/-- [core::tuple::{impl core::cmp::PartialOrd<(U, T)> for (U, T)}::partial_cmp]:
    Source: '/rustc/library/core/src/tuple.rs', lines 69:16-69:76; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 231:0-231:37
    Name pattern: [core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::partial_cmp]
    Visibility: public
    Model: `core/src/tuple.rs`, `lexical_partial_cmp`. -/
@[rust_fun
  "core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::partial_cmp"]
def Pair.Insts.CoreCmpPartialOrdPair.partial_cmp
  {U : Type _} {T : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd U U)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd T T) (x y : U × T) : Result (Option Ordering) := do
  let o ← cmpPartialOrdInst.partial_cmp x.1 y.1
  if o = some Ordering.eq then cmpPartialOrdInst1.partial_cmp x.2 y.2 else ok o

/-- [core::tuple::{impl core::cmp::Ord for (U, T)}::cmp]:
    Source: '/rustc/library/core/src/tuple.rs', lines 106:16-106:60; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 231:0-231:37
    Name pattern: [core::tuple::{core::cmp::Ord<(@U, @T)>}::cmp]
    Visibility: public
    Model: `core/src/tuple.rs`, `lexical_cmp`. -/
@[rust_fun "core::tuple::{core::cmp::Ord<(@U, @T)>}::cmp"]
def Pair.Insts.CoreCmpOrd.cmp
  {U : Type _} {T : Type _} (cmpOrdInst : core.cmp.Ord U) (cmpOrdInst1 : core.cmp.Ord T)
  (x y : U × T) : Result Ordering := do
  let o ← cmpOrdInst.cmp x.1 y.1
  if o = Ordering.eq then cmpOrdInst1.cmp x.2 y.2 else ok o

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get_key_value]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1092:4-1095:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get_key_value]
    Visibility: public
    Model: hashbrown `get_inner`: `None` on an empty map without hashing, otherwise `make_hash` of the query and the entry whose key equals it (`findEntry`). -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get_key_value"]
def std.collections.hash.map.HashMap.get_key_value
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Q : Type _}
  {Clause2_Hasher : Type _} (corecmpEqInst : core.cmp.Eq K) (corehashHashInst :
  core.hash.Hash K) (corehashBuildHasherInst : core.hash.BuildHasher S
  Clause2_Hasher) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (corehashHashInst1 : core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q)
  (m : std.collections.hash.map.HashMap K V S A) (q : Q) : Result (Option (K × V)) :=
  if m.entries = [] then ok none else do
    let _ ← MercVerified.Model.makeHash corehashHashInst1 corehashBuildHasherInst m.hash_builder q
    MercVerified.Model.findEntry coreborrowBorrowInst corecmpEqInst1 q m.entries

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1332:4-1332:53
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert]
    Visibility: public
    Model: hashbrown `insert`: `make_hash` of the key, then the value of an equal key is replaced (the key kept) or the entry is added (`insertEntry`). Growing rehashes the stored keys, which calls `hash` on them; that is not modelled (it matters only for a failing `Hash`). -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert"]
def std.collections.hash.map.HashMap.insert
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
  (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) :
  Result ((Option V) × (std.collections.hash.map.HashMap K V S A)) := do
  let _ ← MercVerified.Model.makeHash corehashHashInst corehashBuildHasherInst m.hash_builder k
  let (o, es) ← MercVerified.Model.insertEntry corecmpEqInst k v m.entries
  ok (o, { m with entries := es })

/-- [std::collections::hash::map::{impl core::default::Default for std::collections::hash::map::HashMap<K, V, S, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1494:4-1494:36
    Name pattern: [std::collections::hash::map::{core::default::Default<std::collections::hash::map::HashMap<@K, @V, @S, alloc::alloc::Global>>}::default]
    Visibility: public
    Model: `HashMap::with_hasher(Default::default())` (`map.rs:1494`): empty, with `S::default()`. -/
@[rust_fun
  "std::collections::hash::map::{core::default::Default<std::collections::hash::map::HashMap<@K, @V, @S, alloc::alloc::Global>>}::default"]
def std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
  (K : Type _) (V : Type _) {S : Type _} (coredefaultDefaultInst :
  core.default.Default S) :
  Result (std.collections.hash.map.HashMap K V S alloc.alloc.Global) := do
  let s ← coredefaultDefaultInst.default
  ok ⟨[], s⟩

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::clear]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 539:4-539:27
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::clear]
    Visibility: public
    Model: removes every element, keeps the hasher (`set.rs:539`). -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::clear"]
def std.collections.hash.set.HashSet.clear
  {T : Type _} {S : Type _} {A : Type _} (s : std.collections.hash.set.HashSet T S A) :
  Result (std.collections.hash.set.HashSet T S A) :=
  ok { s with entries := [] }

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::contains]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 806:4-809:21
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::contains]
    Visibility: public
    Model: `self.base.contains(value)` (`set.rs:806`), the lookup of `HashMap::get_key_value`. -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::contains"]
def std.collections.hash.set.HashSet.contains
  {T : Type _} {S : Type _} {A : Type _} {Q : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq T) (corehashHashInst : core.hash.Hash T)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
  (coreborrowBorrowInst : core.borrow.Borrow T Q) (corehashHashInst1 :
  core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q)
  (s : std.collections.hash.set.HashSet T S A) (q : Q) : Result Bool :=
  if s.entries = [] then ok false else do
    let _ ← MercVerified.Model.makeHash corehashHashInst1 corehashBuildHasherInst s.hash_builder q
    MercVerified.Model.findElem coreborrowBorrowInst corecmpEqInst1 q s.entries

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1034:4-1034:46
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert]
    Visibility: public
    Model: `self.base.insert(value, ())` (`set.rs:1034`): `true` iff no equal element was present; an existing element is kept. -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert"]
def std.collections.hash.set.HashSet.insert
  {T : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq T) (corehashHashInst : core.hash.Hash T)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
  (s : std.collections.hash.set.HashSet T S A) (x : T) :
  Result (Bool × (std.collections.hash.set.HashSet T S A)) := do
  let _ ← MercVerified.Model.makeHash corehashHashInst corehashBuildHasherInst s.hash_builder x
  let b ← MercVerified.Model.findElem (core.borrow.Borrow.Blanket T) corecmpEqInst x s.entries
  if b then ok (false, s) else ok (true, { s with entries := s.entries ++ [x] })

/-- [alloc::vec::{alloc::vec::Vec<T>}::pop]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 2927:4-2927:38
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::pop]
    Visibility: public
    Model: `None` on an empty vector, otherwise the last element removed (`vec/mod.rs:2927`). -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::pop"]
def alloc.vec.Vec.pop
  {T : Type} (A : Type _) (v : alloc.vec.Vec T) : Result ((Option T) × (alloc.vec.Vec T)) :=
  if h : v.val = [] then ok (none, v)
  else ok (some (v.val.getLast h), alloc.vec.Vec.from v.val.dropLast (by
    simp only [List.length_dropLast]; have := v.property; scalar_tac))

/-- [alloc::vec::{alloc::vec::Vec<T>}::clear]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3133:4-3133:27
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::clear]
    Visibility: public
    Model: the empty vector (`clear` truncates to length 0; the capacity is not modelled). -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::clear"]
def alloc.vec.Vec.clear
  {T : Type} (A : Type _) (_v : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-- [alloc::vec::{alloc::vec::Vec<T>}::resize_with]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3286:4-3288:24
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::resize_with]
    Visibility: public
    Model: truncates, or appends `n - len` results of `f()` in order (`vec/mod.rs`, `resize_with`: `extend_trusted(iter::repeat_with(f).take(n - len))`). The `else` branch is unreachable (`n` is a `usize`). -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::resize_with"]
def alloc.vec.Vec.resize_with
  {T : Type} (A : Type _) {F : Type} (coreopsfunctionFnMutFTupleTInst :
  core.ops.function.FnMut F Unit T) (v : alloc.vec.Vec T) (n : Std.Usize) (f : F) :
  Result (alloc.vec.Vec T) :=
  if n.val ≤ v.val.length then
    ok (alloc.vec.Vec.from (v.val.take n.val) (by simp))
  else do
    let xs ← MercVerified.Model.callN coreopsfunctionFnMutFTupleTInst (n.val - v.val.length) f
    if h : (v.val ++ xs).length ≤ Std.Usize.max then ok (alloc.vec.Vec.from (v.val ++ xs) h)
    else fail .panic

/-- [alloc::vec::{alloc::vec::Vec<T>}::dedup]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3863:4-3863:27
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::dedup]
    Visibility: public
    Model: `dedup_by(|a, b| a == b)` (`vec/mod.rs`): drops every element equal to the last one kept. The `else` branch is unreachable (the result is a sublist). -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::dedup"]
def alloc.vec.Vec.dedup
  {T : Type} (A : Type _) (corecmpPartialEqInst : core.cmp.PartialEq T T)
  (v : alloc.vec.Vec T) : Result (alloc.vec.Vec T) := do
  let r ← MercVerified.Model.dedupM corecmpPartialEqInst.eq v.val
  if h : r.length ≤ Std.Usize.max then ok (alloc.vec.Vec.from r h) else fail .panic

/-- [alloc::vec::{impl core::hash::Hash for alloc::vec::Vec<T>}::hash]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4162:4-4162:44
    Name pattern: [alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T>>}::hash]
    Visibility: public
    Model: `Hash for [T]` (`core/src/hash/mod.rs`): `write_length_prefix(len)` (which is `write_usize`), then every element in turn (`hash_slice`). -/
@[rust_fun "alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T>>}::hash"]
def alloc.vec.Vec.Insts.CoreHashHash.hash
  {T : Type _} (A : Type _) {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H) (v : alloc.vec.Vec T) (h : H) : Result H := do
  let h1 ← Usize.Insts.CoreHashHash.hash corehashHasherInst (alloc.vec.Vec.len v) h
  v.val.foldlM (fun s x => corehashHashInst.hash corehashHasherInst x s) h1

/-- [alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4304:4-4304:60
    Name pattern: [alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, @T>}::extend]
    Visibility: public
    Model: `extend_desugared` (`vec/spec_extend.rs`): `while let Some(x) = iter.next() { push(x) }`; a length beyond `usize::MAX` fails (capacity overflow). -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, @T>}::extend"]
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
  {T : Type} (A : Type _) {I : Type} {Clause0_IntoIter : Type}
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I T Clause0_IntoIter)
  (v : alloc.vec.Vec T) (i : I) : Result (alloc.vec.Vec T) := do
  let it ← coreitertraitscollectIntoIteratorInst.into_iter i
  loop (fun (p : alloc.vec.Vec T × Clause0_IntoIter) => do
    let r ← coreitertraitscollectIntoIteratorInst.iteratorInst.next p.2
    match r.1 with
    | none => ok (ControlFlow.done p.1)
    | some x => do
      let v' ← alloc.vec.Vec.push p.1 x
      ok (ControlFlow.cont (v', r.2))) (v, it)

/-- [alloc::vec::{impl core::cmp::Ord for alloc::vec::Vec<T>}::cmp]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4588:4-4588:43
    Name pattern: [alloc::vec::{core::cmp::Ord<alloc::vec::Vec<@T>>}::cmp]
    Visibility: public
    Model: `Ord for Vec<T>` is `Ord for [T]` (`alloc/src/vec/mod.rs`, `core/src/slice/cmp.rs`). -/
@[rust_fun "alloc::vec::{core::cmp::Ord<alloc::vec::Vec<@T>>}::cmp"]
def alloc.vec.Vec.Insts.CoreCmpOrd.cmp
  {T : Type _} (A : Type _) (corecmpOrdInst : core.cmp.Ord T) (v w : alloc.vec.Vec T) :
  Result Ordering :=
  listCmpM corecmpOrdInst.cmp v.val w.val

/-- [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4616:4-4616:26
    Name pattern: [alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default]
    Visibility: public
    Model: `Vec::new()` (`vec/mod.rs`, `impl Default for Vec<T>`). -/
@[rust_fun
  "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
def alloc.vec.Vec.Insts.CoreDefaultDefault.default
  (T : Type) : Result (alloc.vec.Vec T) := ok (alloc.vec.Vec.new T)

/-- [merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<T>}::new]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 37:4-37:40
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<@T>}::new]
    Visibility: public
    Model: no entries (`compressed_vec.rs:37`). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<@T>}::new"]
def merc_collections.compressed_vec.ByteCompressedVec.new
  {T : Type} (CompressedEntryInst : merc_collections.compressed_vec.CompressedEntry T) :
  Result (merc_collections.compressed_vec.ByteCompressedVec T) := ok ⟨[]⟩

/-- [merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<T>}::push]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 72:4-72:36
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<@T>}::push]
    Visibility: public
    Model: appends (`compressed_vec.rs:72`); the re-encoding of all entries when `bytes_required` grows is not modelled. Failure only beyond `usize::MAX` entries (merc overflows its byte vector earlier). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<@T>}::push"]
def merc_collections.compressed_vec.ByteCompressedVec.push
  {T : Type} (CompressedEntryInst : merc_collections.compressed_vec.CompressedEntry T)
  (v : merc_collections.compressed_vec.ByteCompressedVec T) (x : T) :
  Result (merc_collections.compressed_vec.ByteCompressedVec T) :=
  if v.entries.length < Std.Usize.max then ok ⟨v.entries ++ [x]⟩ else fail .panic

/-- [merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<T>}::index]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 98:4-98:42
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<@T>}::index]
    Visibility: public
    Model: the entry at `i`; out of bounds panics (`compressed_vec.rs:98`, per the documented `# Panics` contract; note that on an empty vector `bytes_per_entry == 0` so Rust currently returns `0` instead of panicking — this model is strictly conservative). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<@T>}::index"]
def merc_collections.compressed_vec.ByteCompressedVec.index
  {T : Type} (CompressedEntryInst : merc_collections.compressed_vec.CompressedEntry T)
  (v : merc_collections.compressed_vec.ByteCompressedVec T) (i : Std.Usize) : Result T :=
  if h : i.val < v.entries.length then ok v.entries[i.val] else fail .panic

/-- [merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<T>}::len]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 118:4-118:30
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<@T>}::len]
    Visibility: public
    Model: the number of entries (`compressed_vec.rs:118`). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::ByteCompressedVec<@T>}::len"]
def merc_collections.compressed_vec.ByteCompressedVec.len
  {T : Type} (CompressedEntryInst : merc_collections.compressed_vec.CompressedEntry T)
  (v : merc_collections.compressed_vec.ByteCompressedVec T) : Result Std.Usize :=
  if h : v.entries.length ≤ Std.Usize.max then ok (Slice.len (Slice.from v.entries h))
  else fail .panic

/-- [merc_collections::compressed_vec::{impl merc_collections::compressed_vec::CompressedEntry for usize}::bytes_required]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 496:4-496:37
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<usize>}::bytes_required]
    Visibility: public
    Model: `(self.max(1).ilog2() / u8::BITS) as usize + 1` (`compressed_vec.rs:497`). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<usize>}::bytes_required"]
def Usize.Insts.Merc_collectionsCompressed_vecCompressedEntry.bytes_required
  (x : Std.Usize) : Result Std.Usize :=
  ok ⟨BitVec.ofNat _ (Nat.log2 (max x.val 1) / 8 + 1)⟩

/-- [merc_collections::compressed_vec::{impl merc_collections::compressed_vec::CompressedEntry for usize}::from_bytes]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 488:4-488:39
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<usize>}::from_bytes]
    Visibility: public
    Model: `compressed_vec.rs:488` (`usizeFromBytes`). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<usize>}::from_bytes"]
def Usize.Insts.Merc_collectionsCompressed_vecCompressedEntry.from_bytes
  (bytes : Slice Std.U8) : Result Std.Usize :=
  ok (MercVerified.Model.usizeFromBytes bytes.val)

/-- [merc_collections::compressed_vec::{impl merc_collections::compressed_vec::CompressedEntry for usize}::to_bytes]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 481:4-481:40
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<usize>}::to_bytes]
    Visibility: public
    Model: `compressed_vec.rs:481` (`usizeToBytes`). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<usize>}::to_bytes"]
def Usize.Insts.Merc_collectionsCompressed_vecCompressedEntry.to_bytes
  (x : Std.Usize) (bytes : Slice Std.U8) : Result (Slice Std.U8) :=
  ok (Slice.from (MercVerified.Model.usizeToBytes x bytes.val) (by
    simp only [MercVerified.Model.usizeToBytes, List.length_mapIdx]; scalar_tac))

/-- [merc_collections::compressed_vec::{impl merc_collections::compressed_vec::CompressedEntry for merc_utilities::tagged_index::TagIndex<T, Tag>}::from_bytes]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 519:4-519:39
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<merc_utilities::tagged_index::TagIndex<@T, @Tag>>}::from_bytes]
    Visibility: public
    Model: `TagIndex::new(T::from_bytes(bytes))` (`compressed_vec.rs:519`). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<merc_utilities::tagged_index::TagIndex<@T, @Tag>>}::from_bytes"]
def
  merc_utilities.tagged_index.TagIndex.Insts.Merc_collectionsCompressed_vecCompressedEntry.from_bytes
  {T : Type _} (Tag : Type _) (CompressedEntryInst :
  merc_collections.compressed_vec.CompressedEntry T) (coremarkerCopyInst :
  core.marker.Copy T) (bytes : Slice Std.U8) :
  Result (merc_utilities.tagged_index.TagIndex T Tag) := do
  let x ← CompressedEntryInst.from_bytes bytes
  ok ⟨x, ()⟩

/-- [merc_collections::compressed_vec::{impl merc_collections::compressed_vec::CompressedEntry for merc_utilities::tagged_index::TagIndex<T, Tag>}::bytes_required]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 515:12-515:45
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<merc_utilities::tagged_index::TagIndex<@T, @Tag>>}::bytes_required]
    Visibility: public
    Model: delegates to the index (`compressed_vec.rs:512`, `delegate!`). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<merc_utilities::tagged_index::TagIndex<@T, @Tag>>}::bytes_required"]
def
  merc_utilities.tagged_index.TagIndex.Insts.Merc_collectionsCompressed_vecCompressedEntry.bytes_required
  {T : Type _} {Tag : Type _} (CompressedEntryInst :
  merc_collections.compressed_vec.CompressedEntry T) (coremarkerCopyInst :
  core.marker.Copy T) (x : merc_utilities.tagged_index.TagIndex T Tag) : Result Std.Usize :=
  CompressedEntryInst.bytes_required x.index

/-- [merc_collections::compressed_vec::{impl merc_collections::compressed_vec::CompressedEntry for merc_utilities::tagged_index::TagIndex<T, Tag>}::to_bytes]:
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 514:12-514:48
    Name pattern: [merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<merc_utilities::tagged_index::TagIndex<@T, @Tag>>}::to_bytes]
    Visibility: public
    Model: delegates to the index (`compressed_vec.rs:512`, `delegate!`). -/
@[rust_fun
  "merc_collections::compressed_vec::{merc_collections::compressed_vec::CompressedEntry<merc_utilities::tagged_index::TagIndex<@T, @Tag>>}::to_bytes"]
def
  merc_utilities.tagged_index.TagIndex.Insts.Merc_collectionsCompressed_vecCompressedEntry.to_bytes
  {T : Type _} {Tag : Type _} (CompressedEntryInst :
  merc_collections.compressed_vec.CompressedEntry T) (coremarkerCopyInst :
  core.marker.Copy T) (x : merc_utilities.tagged_index.TagIndex T Tag)
  (bytes : Slice Std.U8) : Result (Slice Std.U8) :=
  CompressedEntryInst.to_bytes x.index bytes

/-- [merc_data::data_expression::inner::{merc_data::data_expression::inner::DataFunctionSymbol}::copy]:
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 54:0-54:20
    Name pattern: [merc_data::data_expression::inner::{merc_data::data_expression::inner::DataFunctionSymbol}::copy]
    Visibility: public
    Model: borrows the symbol itself. -/
@[rust_fun
  "merc_data::data_expression::inner::{merc_data::data_expression::inner::DataFunctionSymbol}::copy"]
def merc_data.data_expression.inner.DataFunctionSymbol.copy
  (g : merc_data.data_expression.inner.DataFunctionSymbol) : Result merc_data.data_expression.inner.DataFunctionSymbolRef :=
  ok g

/-- [merc_data::data_expression::inner::{impl core::clone::Clone for merc_data::data_expression::inner::DataExpression}::clone]:
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 54:0-54:20
    Name pattern: [merc_data::data_expression::inner::{core::clone::Clone<merc_data::data_expression::inner::DataExpression>}::clone]
    Visibility: public
    Model: the same term (`clone` protects the shared term, it does not copy it). -/
@[rust_fun
  "merc_data::data_expression::inner::{core::clone::Clone<merc_data::data_expression::inner::DataExpression>}::clone"]
def merc_data.data_expression.inner.DataExpression.Insts.CoreCloneClone.clone
  (e : merc_data.data_expression.inner.DataExpression) : Result merc_data.data_expression.inner.DataExpression :=
  ok e

/-- [merc_data::data_expression::inner::{impl core::cmp::Ord for merc_data::data_expression::inner::DataExpression}::cmp]:
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 54:0-54:20
    Name pattern: [merc_data::data_expression::inner::{core::cmp::Ord<merc_data::data_expression::inner::DataExpression>}::cmp]
    Visibility: public
    Model: `exprCmp`, an unspecified linear order. merc compares terms by their address in the term pool (the derived `Ord` of `ATerm`), which the model does not know. -/
@[rust_fun
  "merc_data::data_expression::inner::{core::cmp::Ord<merc_data::data_expression::inner::DataExpression>}::cmp"]
noncomputable def merc_data.data_expression.inner.DataExpression.Insts.CoreCmpOrd.cmp
  (a b : merc_data.data_expression.inner.DataExpression) : Result Ordering :=
  ok (exprCmp a b)

/-- [merc_data::data_expression::inner::{impl core::cmp::PartialEq<merc_data::data_expression::inner::DataExpression> for merc_data::data_expression::inner::DataExpression}::eq]:
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 54:0-54:20
    Name pattern: [merc_data::data_expression::inner::{core::cmp::PartialEq<merc_data::data_expression::inner::DataExpression, merc_data::data_expression::inner::DataExpression>}::eq]
    Visibility: public
    Model: equality of terms (pointer equality of maximally shared terms is structural equality). -/
@[rust_fun
  "merc_data::data_expression::inner::{core::cmp::PartialEq<merc_data::data_expression::inner::DataExpression, merc_data::data_expression::inner::DataExpression>}::eq"]
def merc_data.data_expression.inner.DataExpression.Insts.CoreCmpPartialEqDataExpression.eq
  (a b : merc_data.data_expression.inner.DataExpression) : Result Bool :=
  ok (decide (a = b))

/-- [merc_data::data_expression::inner::{impl core::cmp::PartialEq<merc_data::data_expression::inner::DataFunctionSymbolRef<'a>> for merc_data::data_expression::inner::DataFunctionSymbolRef<'a>}::eq]:
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 54:0-54:20
    Name pattern: [merc_data::data_expression::inner::{core::cmp::PartialEq<merc_data::data_expression::inner::DataFunctionSymbolRef<'a>, merc_data::data_expression::inner::DataFunctionSymbolRef<'a>>}::eq]
    Visibility: public
    Model: equality of symbols (pointer equality of maximally shared terms is structural equality). -/
@[rust_fun
  "merc_data::data_expression::inner::{core::cmp::PartialEq<merc_data::data_expression::inner::DataFunctionSymbolRef<'a>, merc_data::data_expression::inner::DataFunctionSymbolRef<'a>>}::eq"]
def merc_data.data_expression.inner.DataFunctionSymbolRef.Insts.CoreCmpPartialEqDataFunctionSymbolRef.eq
  (r r' : merc_data.data_expression.inner.DataFunctionSymbolRef) : Result Bool :=
  ok (decide (r = r'))

/-- [merc_data::data_expression::inner::{impl merc_aterm::aterm::Term for merc_data::data_expression::inner::DataExpression}::shared]:
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 54:0-54:20
    Name pattern: [merc_data::data_expression::inner::{merc_aterm::aterm::Term<merc_data::data_expression::inner::DataExpression>}::shared]
    Visibility: public
    Model: the pointer carries no content (see `StablePointer`). -/
@[rust_fun
  "merc_data::data_expression::inner::{merc_aterm::aterm::Term<merc_data::data_expression::inner::DataExpression>}::shared"]
def merc_data.data_expression.inner.DataExpression.Insts.Merc_atermAtermTerm.shared
  (e : merc_data.data_expression.inner.DataExpression) :
  Result (merc_unsafety.stable_pointer_set.StablePointer merc_aterm.storage.shared_term.SharedTerm) :=
  ok ()

/-- [merc_data::data_expression::inner::{impl merc_aterm::aterm::Term for merc_data::data_expression::inner::DataExpression}::borrow]:
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 54:0-54:20
    Name pattern: [merc_data::data_expression::inner::{merc_aterm::aterm::Term<merc_data::data_expression::inner::DataExpression>}::borrow]
    Visibility: public
    Model: the expression itself (see `ATermRef`). -/
@[rust_fun
  "merc_data::data_expression::inner::{merc_aterm::aterm::Term<merc_data::data_expression::inner::DataExpression>}::borrow"]
def merc_data.data_expression.inner.DataExpression.Insts.Merc_atermAtermTerm.borrow
  (e : merc_data.data_expression.inner.DataExpression) : Result merc_aterm.aterm.ATermRef :=
  ok e

/-- [merc_data::data_expression::inner::{merc_data::data_expression::inner::DataExpression}::data_function_symbol]:
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 100:8-100:71
    Name pattern: [merc_data::data_expression::inner::{merc_data::data_expression::inner::DataExpression}::data_function_symbol]
    Visibility: public
    Model: the symbol of a function symbol or of an application of one (`data_expression.rs:100`); a panic for every other kind, including an application whose head is not a function symbol (converting the head into a `DataFunctionSymbolRef` checks it with a `debug_assert!`, `merc_derive_terms.rs:288`, and merc-verified models debug builds). -/
@[rust_fun
  "merc_data::data_expression::inner::{merc_data::data_expression::inner::DataExpression}::data_function_symbol"]
def merc_data.data_expression.inner.DataExpression.data_function_symbol
  (e : merc_data.data_expression.inner.DataExpression) : Result merc_data.data_expression.inner.DataFunctionSymbolRef :=
  match e with
  | .app (.sym f) _ => ok f
  | .sym f => ok f
  | _ => fail .panic

/-- [merc_data::data_terms::is_data_variable]:
    Source: '3rd-party/merc/crates/rewriter/data/src/data_terms.rs', lines 257:0-257:50
    Name pattern: [merc_data::data_terms::is_data_variable]
    Visibility: public
    Model: whether the head symbol of the term is `DataVarId` (`data_terms.rs:117`), i.e. whether the borrowed expression is a variable. -/
@[rust_fun "merc_data::data_terms::is_data_variable"]
def merc_data.data_terms.is_data_variable
  {T : Type _} (merc_atermatermTermInst : merc_aterm.aterm.Term T) (t : T) : Result Bool := do
  let a ← merc_atermatermTermInst.borrow t
  match a with
  | .var _ _ => ok true
  | _ => ok false

/-- [merc_io::progress::{merc_io::progress::TimeProgress<T>}::print]:
    Source: '3rd-party/merc/crates/core/io/src/progress.rs', lines 38:4-38:34
    Name pattern: [merc_io::progress::{merc_io::progress::TimeProgress<@T>}::print]
    Visibility: public
    Model: `()`; the stored progress callback that it may invoke (e.g. `log::info!`) is not modelled (`progress.rs:38`). -/
@[rust_fun "merc_io::progress::{merc_io::progress::TimeProgress<@T>}::print"]
def merc_io.progress.TimeProgress.print
  {T : Type} (_p : merc_io.progress.TimeProgress T) (_t : T) : Result Unit := ok ()

/-- [merc_reduction::block_partition::{merc_reduction::block_partition::Block}::assert_consistent]:
    Source: '3rd-party/merc/crates/transition_systems/reduction/src/block_partition.rs', lines 532:4-544:5
    Name pattern: [merc_reduction::block_partition::{merc_reduction::block_partition::Block}::assert_consistent]
    Model: the three `debug_assert!` checks of `Block::assert_consistent` (debug build):
    `begin < end`, `begin ≤ marked_split`, and `marked_split ≤ end`. Panics if any fails. -/
@[rust_fun
  "merc_reduction::block_partition::{merc_reduction::block_partition::Block}::assert_consistent"]
def merc_reduction.block_partition.Block.assert_consistent
    (self : merc_reduction.block_partition.Block) : Result Unit :=
  if self.begin.val < self.«end».val ∧
     self.begin.val ≤ self.marked_split.val ∧
     self.marked_split.val ≤ self.«end».val then
    ok ()
  else
    fail .panic

open Classical in
/-- [merc_reduction::block_partition::{merc_reduction::block_partition::BlockPartition}::assert_consistent]:
    Source: '3rd-party/merc/crates/transition_systems/reduction/src/block_partition.rs', lines 953:4-998:5
    Name pattern: [merc_reduction::block_partition::{merc_reduction::block_partition::BlockPartition}::assert_consistent]
    Model: the `debug_assert!` and slice/vector bounds checks of
    `BlockPartition::assert_consistent` (debug build), returning `ok true` iff
    `MercVerified.Model.BlockPartitionConsistent self` holds and `fail .panic` otherwise. -/
@[rust_fun
  "merc_reduction::block_partition::{merc_reduction::block_partition::BlockPartition}::assert_consistent"]
noncomputable def merc_reduction.block_partition.BlockPartition.assert_consistent
    (self : merc_reduction.block_partition.BlockPartition) : Result Bool :=
  if MercVerified.Model.BlockPartitionConsistent self then ok true else fail .panic

/-- [merc_utilities::timing::{merc_utilities::timing::Timing}::measure]:
    Source: '3rd-party/merc/crates/core/utilities/src/timing.rs', lines 38:4-40:25
    Name pattern: [merc_utilities::timing::{merc_utilities::timing::Timing}::measure]
    Visibility: public
    Model: runs the closure and returns its result (`timing.rs:38`); the measured duration is not modelled. -/
@[rust_fun "merc_utilities::timing::{merc_utilities::timing::Timing}::measure"]
def merc_utilities.timing.Timing.measure
  {F : Type _} {O : Type _} (coreopsfunctionFnOnceFTupleOInst :
  core.ops.function.FnOnce F Unit O) (_timing : merc_utilities.timing.Timing) (_s : Str)
  (f : F) : Result O :=
  coreopsfunctionFnOnceFTupleOInst.call_once f ()

/-- [rustc_hash::{impl core::default::Default for rustc_hash::FxBuildHasher}::default]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.2/src/lib.rs', lines 344:44-344:51
    Name pattern: [rustc_hash::{core::default::Default<rustc_hash::FxBuildHasher>}::default]
    Visibility: public
    Model: the unit struct (`lib.rs:344`, derived `Default`). -/
@[rust_fun
  "rustc_hash::{core::default::Default<rustc_hash::FxBuildHasher>}::default"]
def rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default
  : Result rustc_hash.FxBuildHasher := ok ()

/-- [rustc_hash::{impl core::hash::BuildHasher<rustc_hash::FxHasher> for rustc_hash::FxBuildHasher}::build_hasher]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.2/src/lib.rs', lines 350:4-350:38
    Name pattern: [rustc_hash::{core::hash::BuildHasher<rustc_hash::FxBuildHasher, rustc_hash::FxHasher>}::build_hasher]
    Visibility: public
    Model: a fresh hasher (`lib.rs:350`, `FxHasher::default()`), which has been fed no bytes. -/
@[rust_fun
  "rustc_hash::{core::hash::BuildHasher<rustc_hash::FxBuildHasher, rustc_hash::FxHasher>}::build_hasher"]
def rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.build_hasher
  (_b : rustc_hash.FxBuildHasher) : Result rustc_hash.FxHasher := ok ⟨[]⟩

/-- [rustc_hash::{impl core::hash::Hasher for rustc_hash::FxHasher}::finish]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.2/src/lib.rs', lines 192:4-192:27
    Name pattern: [rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::finish]
    Visibility: public
    Model: some hash value of the bytes written (`lib.rs:192`; the value is not specified). -/
@[rust_fun "rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::finish"]
noncomputable def rustc_hash.FxHasher.Insts.CoreHashHasher.finish
  (h : rustc_hash.FxHasher) : Result Std.U64 := ok (MercVerified.Model.fxFinish h.bytes)

/-- [rustc_hash::{impl core::hash::Hasher for rustc_hash::FxHasher}::write]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.2/src/lib.rs', lines 130:4-130:37
    Name pattern: [rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::write]
    Visibility: public
    Model: records the bytes (`lib.rs:130`). -/
@[rust_fun "rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::write"]
def rustc_hash.FxHasher.Insts.CoreHashHasher.write
  (h : rustc_hash.FxHasher) (s : Slice Std.U8) : Result rustc_hash.FxHasher :=
  ok ⟨h.bytes ++ s.val⟩

/-- [merc_utilities::tagged_index::{impl core::hash::Hash for merc_utilities::tagged_index::TagIndex<T, Tag>}::hash]:
    Source: '3rd-party/merc/crates/core/utilities/src/tagged_index.rs', lines 83:4-83:55
    Name pattern: [merc_utilities::tagged_index::{core::hash::Hash<merc_utilities::tagged_index::TagIndex<@T, @Tag>>}::hash]
    Visibility: public
    Model: `self.index.hash(state)` (`tagged_index.rs:83`). -/
@[rust_fun
  "merc_utilities::tagged_index::{core::hash::Hash<merc_utilities::tagged_index::TagIndex<@T, @Tag>>}::hash"]
def merc_utilities.tagged_index.TagIndex.Insts.CoreHashHash.hash
  {T : Type _} {Tag : Type _} {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H)
  (x : merc_utilities.tagged_index.TagIndex T Tag) (h : H) : Result H :=
  corehashHashInst.hash corehashHasherInst x.index h

/-- [merc_reduction::signature_refinement::new_worklist_progress]:
    Source: '3rd-party/merc/crates/transition_systems/reduction/src/signature_refinement.rs', lines 1383:0-1383:58
    Name pattern: [merc_reduction::signature_refinement::new_worklist_progress]
    Model: a ticker (`signature_refinement.rs:1383`). -/
@[rust_fun "merc_reduction::signature_refinement::new_worklist_progress"]
def merc_reduction.signature_refinement.new_worklist_progress
  : Result (merc_io.progress.TimeProgress (Std.Usize × Std.Usize)) := ok ⟨⟩

/-- [merc_sabre::rewrite_specification::{impl core::clone::Clone for merc_sabre::rewrite_specification::Rule}::clone]:
    Source: '3rd-party/merc/crates/rewriter/sabre/src/rewrite_specification.rs', lines 106:16-106:21
    Name pattern: [merc_sabre::rewrite_specification::{core::clone::Clone<merc_sabre::rewrite_specification::Rule>}::clone]
    Visibility: public
    Model: the same rule (derived `Clone`, `rewrite_specification.rs:106`; cloning a term protects it, see `DataExpression::clone`). -/
@[rust_fun
  "merc_sabre::rewrite_specification::{core::clone::Clone<merc_sabre::rewrite_specification::Rule>}::clone"]
def merc_sabre.rewrite_specification.Rule.Insts.CoreCloneClone.clone
  (r : merc_sabre.rewrite_specification.Rule) : Result merc_sabre.rewrite_specification.Rule :=
  ok r

/-- [merc_sabre::rewrite_specification::{impl core::cmp::PartialEq<merc_sabre::rewrite_specification::Rule> for merc_sabre::rewrite_specification::Rule}::eq]:
    Source: '3rd-party/merc/crates/rewriter/sabre/src/rewrite_specification.rs', lines 106:27-106:36
    Name pattern: [merc_sabre::rewrite_specification::{core::cmp::PartialEq<merc_sabre::rewrite_specification::Rule, merc_sabre::rewrite_specification::Rule>}::eq]
    Visibility: public
    Model: equality of rules. The derived `PartialEq` (`rewrite_specification.rs:106`) compares `conditions`, `lhs` and `rhs` with `==`, which is equality for each. -/
@[rust_fun
  "merc_sabre::rewrite_specification::{core::cmp::PartialEq<merc_sabre::rewrite_specification::Rule, merc_sabre::rewrite_specification::Rule>}::eq"]
def merc_sabre.rewrite_specification.Rule.Insts.CoreCmpPartialEqRule.eq
  (a b : merc_sabre.rewrite_specification.Rule) : Result Bool :=
  ok (decide (a = b))

/-- [merc_sabre::rewrite_specification::{impl core::cmp::Ord for merc_sabre::rewrite_specification::Rule}::cmp]:
    Source: '3rd-party/merc/crates/rewriter/sabre/src/rewrite_specification.rs', lines 106:44-106:47
    Name pattern: [merc_sabre::rewrite_specification::{core::cmp::Ord<merc_sabre::rewrite_specification::Rule>}::cmp]
    Visibility: public
    Model: `ruleCmp`, the derived `Ord` (`rewrite_specification.rs:106`): lexicographic on `conditions`, `lhs`, `rhs`. -/
@[rust_fun
  "merc_sabre::rewrite_specification::{core::cmp::Ord<merc_sabre::rewrite_specification::Rule>}::cmp"]
noncomputable def merc_sabre.rewrite_specification.Rule.Insts.CoreCmpOrd.cmp
  (a b : merc_sabre.rewrite_specification.Rule) : Result Ordering :=
  ok (ruleCmp a b)

/-- [smallvec::{impl smallvec::Array<T> for [T; 4usize]}::size]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 2651:16-2651:34; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 2658:0-2662:1
    Name pattern: [smallvec::{smallvec::Array<[@T; 4], @T>}::size]
    Visibility: public
    Model: `[T; 4]` holds 4 elements inline. -/
@[rust_fun "smallvec::{smallvec::Array<[@T; 4], @T>}::size"]
def ArrayT4.Insts.SmallvecArray.size (T : Type _) : Result Std.Usize := ok 4#usize

/-- [smallvec::{impl core::clone::Clone for smallvec::SmallVec<A, Clause0_Item>}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 2381:4-2381:34
    Name pattern: [smallvec::{core::clone::Clone<smallvec::SmallVec<@A, @Clause0_Item>>}::clone]
    Visibility: public
    Model: clones every element (`lib.rs:2381`). -/
@[rust_fun
  "smallvec::{core::clone::Clone<smallvec::SmallVec<@A, @Clause0_Item>>}::clone"]
def smallvec.SmallVec.Insts.CoreCloneClone.clone
  {A : Type} {Clause0_Item : Type} (ArrayInst : smallvec.Array A Clause0_Item)
  (corecloneCloneInst : core.clone.Clone Clause0_Item) (v : smallvec.SmallVec A Clause0_Item) :
  Result (smallvec.SmallVec A Clause0_Item) := do
  let l ← v.val.mapM corecloneCloneInst.clone
  ok ⟨l⟩

/-- [smallvec::{impl core::cmp::Ord for smallvec::SmallVec<A, Clause0_Item>}::cmp]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 2421:4-2421:55
    Name pattern: [smallvec::{core::cmp::Ord<smallvec::SmallVec<@A, @Clause0_Item>>}::cmp]
    Visibility: public
    Model: `Ord::cmp(&**self, &**other)` (`smallvec` 1.16.6 `lib.rs:2421`). -/
@[rust_fun
  "smallvec::{core::cmp::Ord<smallvec::SmallVec<@A, @Clause0_Item>>}::cmp"]
def smallvec.SmallVec.Insts.CoreCmpOrd.cmp
  {A : Type} {Clause0_Item : Type} (ArrayInst : smallvec.Array A Clause0_Item)
  (corecmpOrdInst : core.cmp.Ord Clause0_Item) (v w : smallvec.SmallVec A Clause0_Item) :
  Result Ordering :=
  listCmpM corecmpOrdInst.cmp v.val w.val

/-- [smallvec::{impl core::cmp::PartialEq<smallvec::SmallVec<B, Clause1_Item>> for smallvec::SmallVec<A, Clause0_Item>}::eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 2403:4-2403:45
    Name pattern: [smallvec::{core::cmp::PartialEq<smallvec::SmallVec<@A, @Clause0_Item>, smallvec::SmallVec<@B, @Clause1_Item>>}::eq]
    Visibility: public
    Model: `self[..] == other[..]` (`lib.rs:2403`). -/
@[rust_fun
  "smallvec::{core::cmp::PartialEq<smallvec::SmallVec<@A, @Clause0_Item>, smallvec::SmallVec<@B, @Clause1_Item>>}::eq"]
def smallvec.SmallVec.Insts.CoreCmpPartialEqSmallVec.eq
  {A : Type} {B : Type} {Clause0_Item : Type} {Clause1_Item : Type}
  (ArrayInst : smallvec.Array A Clause0_Item) (ArrayInst1 : smallvec.Array B Clause1_Item)
  (corecmpPartialEqInst : core.cmp.PartialEq Clause0_Item Clause1_Item)
  (v : smallvec.SmallVec A Clause0_Item) (w : smallvec.SmallVec B Clause1_Item) : Result Bool :=
  sliceEq corecmpPartialEqInst.eq v.val w.val

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::new]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 906:4-906:31
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::new]
    Visibility: public
    Model: the empty vector (`lib.rs:906`). -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::new"]
def smallvec.SmallVec.new
  {A : Type} {Clause0_Item : Type} (ArrayInst : smallvec.Array A Clause0_Item) :
  Result (smallvec.SmallVec A Clause0_Item) :=
  ok ⟨[]⟩

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::push]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 1261:4-1261:42
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::push]
    Visibility: public
    Model: appends (`lib.rs:1261`); allocation failure excluded, only a length beyond `usize::MAX` panics. -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::push"]
def smallvec.SmallVec.push
  {A : Type} {Clause0_Item : Type} (ArrayInst : smallvec.Array A Clause0_Item)
  (v : smallvec.SmallVec A Clause0_Item) (x : Clause0_Item) :
  Result (smallvec.SmallVec A Clause0_Item) :=
  if v.val.length < Std.Usize.max then ok ⟨v.val ++ [x]⟩ else fail .panic

/-- [merc_sabre::set_automaton::automaton::data_arguments_vec]:
    Source: '3rd-party/merc/crates/rewriter/sabre/src/set_automaton/automaton.rs', lines 1066:0-1066:64
    Name pattern: [merc_sabre::set_automaton::automaton::data_arguments_vec]
    Model: the arguments of an application, and no arguments for every other kind (`automaton.rs:1066`, `DataExpressionKind::data_arguments`, `data_expression.rs:771`). A `Vec` cannot hold more than `usize::MAX` elements; the model panics there. -/
@[rust_fun "merc_sabre::set_automaton::automaton::data_arguments_vec"]
def merc_sabre.set_automaton.automaton.data_arguments_vec
  (t : merc_data.data_expression.inner.DataExpression) : Result (alloc.vec.Vec merc_data.data_expression.inner.DataExpression) :=
  match t with
  | .app _ args =>
    if h : args.length ≤ Std.Usize.max then ok (alloc.vec.Vec.from args h) else fail .panic
  | _ => ok (alloc.vec.Vec.from [] (by simp))

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::len]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 1088:4-1088:30
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::len]
    Visibility: public
    Model: the number of elements (`lib.rs:1088`). -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::len"]
def smallvec.SmallVec.len
  {A : Type} {Clause0_Item : Type} (ArrayInst : smallvec.Array A Clause0_Item)
  (v : smallvec.SmallVec A Clause0_Item) : Result Std.Usize :=
  if h : v.val.length ≤ Std.Usize.max then ok (Slice.len (Slice.from v.val h)) else fail .panic

/-- [smallvec::{impl core::ops::deref::Deref<[Clause0_Item]> for smallvec::SmallVec<A, Clause0_Item>}::deref]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 2104:4-2104:33
    Name pattern: [smallvec::{core::ops::deref::Deref<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref]
    Visibility: public
    Model: the slice of the elements (`lib.rs:2104`); a `SmallVec` in memory has at most `usize::MAX` elements. -/
@[rust_fun
  "smallvec::{core::ops::deref::Deref<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref"]
def smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
  {A : Type} {Clause0_Item : Type} (ArrayInst : smallvec.Array A Clause0_Item)
  (v : smallvec.SmallVec A Clause0_Item) : Result (Slice Clause0_Item) :=
  if h : v.val.length ≤ Std.Usize.max then ok (Slice.from v.val h) else fail .panic

/-- [smallvec::{impl core::convert::From<&'a [Clause0_Item]> for smallvec::SmallVec<A, Clause0_Item>}::from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 2267:4-2267:48
    Name pattern: [smallvec::{core::convert::From<smallvec::SmallVec<@A, @Clause0_Item>, &'a [@Clause0_Item]>}::from]
    Visibility: public
    Model: clones every element of the slice (`lib.rs:2267`). -/
@[rust_fun
  "smallvec::{core::convert::From<smallvec::SmallVec<@A, @Clause0_Item>, &'a [@Clause0_Item]>}::from"]
def smallvec.SmallVec.Insts.CoreConvertFromSharedASlice.from
  {A : Type} {Clause0_Item : Type} (ArrayInst : smallvec.Array A Clause0_Item)
  (corecloneCloneInst : core.clone.Clone Clause0_Item) (s : Slice Clause0_Item) :
  Result (smallvec.SmallVec A Clause0_Item) := do
  let l ← s.val.mapM corecloneCloneInst.clone
  ok ⟨l⟩


/-- The comparison of an `Ord` instance never fails and is a total preorder:
    `cmp a b = gt ↔ cmp b a = lt`, and `a ≤ b`, `b ≤ c` imply `a ≤ c` (with `x ≤ y` meaning
    `cmp x y ≠ gt`). This is the standing (documented) requirement of `sort_unstable`. -/
def core.cmp.Ord.IsTotalOrder {T : Type} (I : core.cmp.Ord T) : Prop :=
  (∀ a b, ∃ o, I.cmp a b = ok o) ∧
  (∀ a b, I.cmp a b = ok Ordering.gt ↔ I.cmp b a = ok Ordering.lt) ∧
  (∀ a b c, I.cmp a b ≠ ok Ordering.gt → I.cmp b c ≠ ok Ordering.gt → I.cmp a c ≠ ok Ordering.gt)

/-- A comparison function that is a total preorder, as `IsTotalOrder` for an `Ord` instance:
    `c a b = gt ↔ c b a = lt`, and `a ≤ b`, `b ≤ c` imply `a ≤ c` (with `x ≤ y` meaning
    `c x y ≠ gt`). The documented requirement of `sort_unstable_by` on its closure. -/
def Ordering.IsTotalPreorder {T : Type} (c : T → T → Ordering) : Prop :=
  (∀ a b, c a b = Ordering.gt ↔ c b a = Ordering.lt) ∧
  (∀ a b d, c a b ≠ Ordering.gt → c b d ≠ Ordering.gt → c a d ≠ Ordering.gt)

/-- `Vec::clear` never fails, and empties the vector - the only property that
    `MercVerified/Reduction/` and `MercVerified/Lts/` needs (the initial contents of the reused builder
    are irrelevant to `strong_bisim_signature`). -/
theorem alloc.vec.Vec.clear_spec
  {T : Type} (A : Type) (v : alloc.vec.Vec T) :
  ∃ v', alloc.vec.Vec.clear A v = ok v' ∧ v'.val = [] := ⟨_, rfl, rfl⟩

/-- `PartialEq` instance whose `eq` never fails and is equality of the values. -/
def core.cmp.PartialEq.IsLawfulEq {T : Type} (I : core.cmp.PartialEq T T) : Prop :=
  ∀ a b, ∃ r, I.eq a b = ok r ∧ (r = true ↔ a = b)

/-- `Eq` instance whose `eq` never fails and is equality of the values (so reflexive, symmetric,
    transitive, and a hash consistent with it is just a function of the value). -/
def core.cmp.Eq.IsLawful {T : Type} (I : core.cmp.Eq T) : Prop :=
  core.cmp.PartialEq.IsLawfulEq I.partialEqInst

/-- `Hasher` whose `write` and `finish` never fail. -/
def core.hash.Hasher.IsTotal {H : Type} (I : core.hash.Hasher H) : Prop :=
  (∀ h s, ∃ h', I.write h s = ok h') ∧ (∀ h, ∃ r, I.finish h = ok r)

/-- `Hash` instance whose `hash` never fails when run with a total `Hasher`. -/
def core.hash.Hash.IsTotal {T : Type} (I : core.hash.Hash T) : Prop :=
  ∀ {H : Type} (HI : core.hash.Hasher H), core.hash.Hasher.IsTotal HI →
    ∀ x h, ∃ h', I.hash HI x h = ok h'

/-- `BuildHasher` whose `build_hasher` never fails and whose hashers are total. -/
def verified.core.hash.BuildHasher.IsTotal {S Hs : Type}
    (B : verified.core.hash.BuildHasher S Hs) : Prop :=
  (∀ s, ∃ h, B.build_hasher s = ok h) ∧ core.hash.Hasher.IsTotal B.HasherInst

/-- `Vec::dedup` with a lawful equality (`IsLawfulEq`: `eq` never fails and is equality) never
    fails and removes exactly the *consecutive* duplicates: the result is a sub-list of the input
    with the same elements, in which no two neighbours are equal. -/
theorem alloc.vec.Vec.dedup_spec
  {T : Type} (A : Type) (corecmpPartialEqInst : core.cmp.PartialEq T T)
  (hEq : core.cmp.PartialEq.IsLawfulEq corecmpPartialEqInst) (v : alloc.vec.Vec T) :
  ∃ v', alloc.vec.Vec.dedup A corecmpPartialEqInst v = ok v' ∧
    (∀ x, x ∈ v'.val ↔ x ∈ v.val) ∧ List.Sublist v'.val v.val ∧
    List.IsChain (fun a b => a ≠ b) v'.val := by
  have key : ∃ r, MercVerified.Model.dedupM corecmpPartialEqInst.eq v.val = ok r ∧
      (∀ x, x ∈ r ↔ x ∈ v.val) ∧ r.Sublist v.val ∧ List.IsChain (fun a b => a ≠ b) r := by
    cases hv : v.val with
    | nil => exact ⟨[], rfl, by simp, List.Sublist.refl _, List.IsChain.nil⟩
    | cons x xs =>
      obtain ⟨r, hr, hm, hs, hc, -⟩ := MercVerified.Model.dedupFrom_spec _ hEq xs x
      exact ⟨r, hr, hm, hs, hc⟩
  obtain ⟨r, hr, hm, hs, hc⟩ := key
  have hb : r.length ≤ Std.Usize.max := hs.length_le.trans (by have := v.property; scalar_tac)
  refine ⟨_, by simp only [alloc.vec.Vec.dedup, hr, Std.bind_ok]; rw [dite_cond_eq_true (eq_true hb)],
    ?_, ?_, ?_⟩
  · simpa using hm
  · simpa using hs
  · simpa using hc

/-- `Vec::pop` on the empty vector returns `None` and leaves the vector
    unchanged - the exact Rust semantics of
    `alloc::vec::Vec::<T>::pop` restricted to `self.is_empty()`. -/
theorem alloc.vec.Vec.pop_nil_spec
  {T : Type} (A : Type) (v : alloc.vec.Vec T) (h : v.val = []) :
  alloc.vec.Vec.pop A v = ok (none, v) := by simp [alloc.vec.Vec.pop, h]

/-- `Vec::pop` on a non-empty vector removes its *last* element - the exact
    Rust semantics of `alloc::vec::Vec::<T>::pop` restricted to `h : v.val = rest ++ [x]`. -/
theorem alloc.vec.Vec.pop_cons_spec
  {T : Type} (A : Type) (v : alloc.vec.Vec T) (x : T) (rest : List T)
  (h : v.val = rest ++ [x]) :
  ∃ v', alloc.vec.Vec.pop A v = ok (some x, v') ∧ v'.val = rest := by
  have hne : v.val ≠ [] := by simp [h]
  unfold alloc.vec.Vec.pop
  rw [dif_neg hne]
  have hx : v.val.getLast hne = x := by simp [h]
  rw [hx]
  exact ⟨_, rfl, by simp [h]⟩

/-- `new_worklist_progress` never fails (it only allocates the progress-ticker
    used to log `(iteration, num_blocks)` pairs via `log::info!`). -/
theorem merc_reduction.signature_refinement.new_worklist_progress_spec :
  ∃ progress : merc_io.progress.TimeProgress (Std.Usize × Std.Usize),
    merc_reduction.signature_refinement.new_worklist_progress = ok progress := ⟨_, rfl⟩

/-- `TimeProgress::print` only invokes its stored progress callback (e.g. `log::info!` in
    `new_worklist_progress`). It never fails, assuming the callback does not panic (excluded like
    I/O and allocation failure). -/
theorem merc_io.progress.TimeProgress.print_spec
  {T : Type} (p : merc_io.progress.TimeProgress T) (t : T) :
  merc_io.progress.TimeProgress.print p t = ok () := rfl

/-- `FnMut` instance whose `call_mut` never fails. -/
def core.ops.function.FnMut.IsTotal {F T : Type} (I : core.ops.function.FnMut F Unit T) : Prop :=
  ∀ f, ∃ r, I.call_mut f () = ok r

/-- `Vec::resize_with` with a closure that never fails (`FnMut.IsTotal`) never fails and yields a
    vector of exactly the requested length (it either extends with calls of `f` or truncates) -
    only its contents are under-specified. Allocation failure is excluded. -/
theorem alloc.vec.Vec.resize_with_spec
  {T : Type} {F : Type} (A : Type)
  (coreopsfunctionFnMutFTupleTInst : core.ops.function.FnMut F Unit T)
  (hf : core.ops.function.FnMut.IsTotal coreopsfunctionFnMutFTupleTInst) :
  (v : alloc.vec.Vec T) → (len : Std.Usize) → (f : F) →
  ∃ w, alloc.vec.Vec.resize_with A coreopsfunctionFnMutFTupleTInst v len f = ok w ∧
    w.val.length = len.val := by
  intro v len f
  unfold alloc.vec.Vec.resize_with
  split
  · next h => exact ⟨_, rfl, by simp; omega⟩
  · next h =>
    obtain ⟨xs, hxs, hl⟩ := MercVerified.Model.callN_ok coreopsfunctionFnMutFTupleTInst hf
      (len.val - v.val.length) f
    have hb : (v.val ++ xs).length ≤ Std.Usize.max := by simp [hl]; scalar_tac
    refine ⟨_, by simp only [hxs, Std.bind_ok]; rw [dite_cond_eq_true (eq_true hb)], ?_⟩
    simp [hl]; omega

/-- `Vec::default` never fails and yields the empty vector. -/
theorem alloc.vec.Vec.Insts.CoreDefaultDefault.default_spec
  (T : Type) : ∃ v : alloc.vec.Vec T,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default T = ok v ∧ v.val = [] := ⟨_, rfl, rfl⟩

/-- `Timing::measure(name, f)` runs the closure and returns its result: it succeeds exactly
    when `f` does, with the same value. -/
theorem merc_utilities.timing.Timing.measure_spec
  {F : Type} {O : Type} (coreopsfunctionFnOnceFTupleOInst :
    core.ops.function.FnOnce F Unit O) :
  (timing : merc_utilities.timing.Timing) → (s : Str) → (f : F) →
  merc_utilities.timing.Timing.measure coreopsfunctionFnOnceFTupleOInst timing s f =
    coreopsfunctionFnOnceFTupleOInst.call_once f () := fun _ _ _ => rfl

/-! ### The specs of the modelled functions

These were axioms; they are now theorems about the models above. Proofs elsewhere use these, not
the definitions of the models. -/

namespace MercVerified.Model

theorem listCmpM_eq {α : Type _} (cmp : α → α → Result Ordering) (c : α → α → Ordering)
    (hc : ∀ a b, cmp a b = ok (c a b)) :
    ∀ l l' : List α, listCmpM cmp l l' = ok (List.compareLex c l l')
  | [], [] => by simp [listCmpM, List.compareLex]
  | [], _ :: _ => by simp [listCmpM, List.compareLex]
  | _ :: _, [] => by simp [listCmpM, List.compareLex]
  | a :: xs, b :: ys => by
    rw [listCmpM, hc, List.compareLex_cons_cons]
    simp only [Std.bind_ok, Std.bind_tc_ok]
    cases c a b <;> simp [listCmpM_eq cmp c hc xs ys, Ordering.then]

theorem listEqM_eq {α : Type _} [DecidableEq α] (eq : α → α → Result Bool)
    (hc : ∀ a b, eq a b = ok (decide (a = b))) :
    ∀ l l' : List α, listEqM eq l l' = ok (decide (l = l'))
  | [], [] => by simp [listEqM]
  | [], _ :: _ => by simp [listEqM]
  | _ :: _, [] => by simp [listEqM]
  | a :: xs, b :: ys => by
    rw [listEqM, hc]
    simp only [Std.bind_ok, Std.bind_tc_ok]
    by_cases h : a = b
    · subst h
      simp [listEqM_eq eq hc xs ys]
    · simp [h]

theorem mapM_ok {α : Type _} (f : α → Result α) (hf : ∀ a, f a = ok a) :
    ∀ l : List α, l.mapM f = ok l
  | [] => rfl
  | a :: xs => by
    rw [List.mapM_cons, hf, mapM_ok f hf xs]
    simp only [Std.bind_tc_ok, Std.pure_tc_eq]

/-- The specification of `sortModel`: for a strict weak order `r` computed by `lt` on the
elements, a permutation in which no element is less than one before it. -/
theorem sortModel_spec {T : Type} (lt : T → T → Result Bool) (s : Slice T) (r : T → T → Bool)
    (hr : ∀ a ∈ s.val, ∀ b ∈ s.val, lt a b = ok (r a b)) (hswo : StrictWeakOn r s.val) :
    ∃ s', sortModel lt s = ok s' ∧ s'.val.Perm s.val ∧
      s'.val.Pairwise (fun a b => r b a = false) := by
  have h : ∃ r : T → T → Bool, (∀ a ∈ s.val, ∀ b ∈ s.val, lt a b = ok (r a b)) ∧
      StrictWeakOn r s.val := ⟨r, hr, hswo⟩
  obtain ⟨hperm, hsort⟩ := Classical.choose_spec (sorted_exists lt s.val h)
  refine ⟨_, by rw [sortModel, dif_pos h], ?_, ?_⟩
  · simpa using hperm
  · simp only [Slice.from_val]
    refine hsort.imp_of_mem ?_
    intro a b ha hb hab
    have ha' := hperm.subset ha
    have hb' := hperm.subset hb
    rw [hr b hb' a ha'] at hab
    exact Result.ok_injective hab

/-- A comparison `c` that is a total preorder on the elements gives the strict weak order
`c a b = lt`. -/
theorem strictWeak_of_preorder {T : Type} (c : T → T → Ordering) (l : List T)
    (h1 : ∀ a ∈ l, ∀ b ∈ l, c a b = Ordering.gt ↔ c b a = Ordering.lt)
    (h2 : ∀ a ∈ l, ∀ b ∈ l, ∀ d ∈ l, c a b ≠ Ordering.gt → c b d ≠ Ordering.gt →
      c a d ≠ Ordering.gt) :
    StrictWeakOn (fun a b => decide (c a b = Ordering.lt)) l := by
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb d hd hba hdb => ?_⟩
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hab ⊢
    rw [← h1 b hb a ha] at hab
    rw [hab]; simp
  · simp only [decide_eq_false_iff_not] at hba hdb ⊢
    rw [← h1 a ha b hb] at hba
    rw [← h1 b hb d hd] at hdb
    rw [← h1 a ha d hd]
    exact h2 a ha b hb d hd hba hdb

/-- In the order of a total preorder, `¬ c b a = lt` is `c a b ≠ gt`. -/
theorem not_lt_swap {T : Type} (c : T → T → Ordering) {a b : T}
    (h1 : c a b = Ordering.gt ↔ c b a = Ordering.lt)
    (h : decide (c b a = Ordering.lt) = false) : c a b ≠ Ordering.gt := by
  simp only [decide_eq_false_iff_not] at h
  rwa [Ne, h1]

end MercVerified.Model

/-- `Ord` instances whose `PartialOrd::partial_cmp` is `Some(cmp)`, as every derived or
`Some(self.cmp(other))` instance is. -/
def core.cmp.Ord.PartialAgrees {T : Type _} (I : core.cmp.Ord T) : Prop :=
  ∀ a b o, I.cmp a b = ok o → I.partialOrdInst.partial_cmp a b = ok (some o)

/-- `Ord` instances whose `PartialOrd::lt` agrees with `cmp`: Rust's sorts call `lt`
(`core/src/slice/mod.rs`), the specs speak of `cmp`. -/
def core.cmp.Ord.LtAgrees {T : Type _} (I : core.cmp.Ord T) : Prop :=
  ∀ a b o, I.cmp a b = ok o → I.partialOrdInst.lt a b = ok (decide (o = Ordering.lt))

/-- `[T]::sort_unstable` with a lawful `Ord` (`IsTotalOrder`) whose `lt` agrees with `cmp`
never fails, and its result is a permutation of its input that is sorted: no element is greater
than one that comes after it. -/
theorem core.slice.Slice.sort_unstable_spec
    {T : Type} (cmpOrdInst : core.cmp.Ord T) (hT : core.cmp.Ord.IsTotalOrder cmpOrdInst)
    (hlt : core.cmp.Ord.LtAgrees cmpOrdInst) (s : Slice T) :
    ∃ s', core.slice.Slice.sort_unstable cmpOrdInst s = ok s' ∧ List.Perm s'.val s.val ∧
      List.Pairwise (fun a b => cmpOrdInst.cmp a b ≠ ok Ordering.gt) s'.val := by
  let c : T → T → Ordering := fun a b => Classical.choose (hT.1 a b)
  have hc : ∀ a b, cmpOrdInst.cmp a b = ok (c a b) := fun a b => Classical.choose_spec (hT.1 a b)
  have h1 : ∀ a b, c a b = Ordering.gt ↔ c b a = Ordering.lt := fun a b => by
    have := hT.2.1 a b
    rw [hc, hc] at this
    simpa using this
  obtain ⟨s', hs', hperm, hsort⟩ := MercVerified.Model.sortModel_spec
    cmpOrdInst.partialOrdInst.lt s (fun a b => decide (c a b = Ordering.lt))
    (fun a _ b _ => hlt a b _ (hc a b))
    (MercVerified.Model.strictWeak_of_preorder c s.val (fun a _ b _ => h1 a b)
      (fun a _ b _ d _ hab hbd => by
        have := hT.2.2 a b d
        rw [hc, hc, hc] at this
        simpa using this (by simpa using hab) (by simpa using hbd)))
  refine ⟨s', hs', hperm, hsort.imp fun {a b} hab => ?_⟩
  rw [hc]
  simpa using MercVerified.Model.not_lt_swap c (h1 a b) hab

/-- `[T]::sort_unstable_by(compare)` with a closure that computes a total preorder `c` on the
elements of the slice without changing its state never fails, and its result is a permutation of
its input in which no element is greater (by `c`) than one that comes after it. -/
theorem core.slice.Slice.sort_unstable_by_spec
    {T F : Type} (fnInst : core.ops.function.FnMut F (T × T) Ordering) (s : Slice T) (f : F)
    (c : T → T → Ordering) (hf : ∀ a ∈ s.val, ∀ b ∈ s.val, fnInst.call_mut f (a, b) = ok (c a b, f))
    (hc : Ordering.IsTotalPreorder c) :
    ∃ s', core.slice.Slice.sort_unstable_by fnInst s f = ok s' ∧ List.Perm s'.val s.val ∧
      List.Pairwise (fun a b => c a b ≠ Ordering.gt) s'.val := by
  obtain ⟨s', hs', hperm, hsort⟩ := MercVerified.Model.sortModel_spec (fun a b => do
      let r ← fnInst.call_mut f (a, b)
      ok (decide (r.1 = Ordering.lt))) s
    (fun a b => decide (c a b = Ordering.lt))
    (fun a ha b hb => by simp only [hf a ha b hb, Std.bind_ok, Std.bind_tc_ok])
    (MercVerified.Model.strictWeak_of_preorder c s.val (fun a _ b _ => hc.1 a b)
      (fun a _ b _ d _ => hc.2 a b d))
  exact ⟨s', hs', hperm, hsort.imp fun {a b} hab => MercVerified.Model.not_lt_swap c (hc.1 a b) hab⟩

/-- `[T]::sort_unstable_by_key(key)` with a closure that computes `key` on the elements of the
slice without changing its state, and a lawful `Ord` on the keys (`IsTotalOrder`) whose `lt`
agrees with `cmp`, never fails, and its result is a permutation of its input in which no element
has a greater key than one that comes after it. -/
theorem core.slice.Slice.sort_unstable_by_key_spec
    {T K F : Type} (fnInst : core.ops.function.FnMut F T K) (ordInst : core.cmp.Ord K)
    (hK : core.cmp.Ord.IsTotalOrder ordInst) (hlt : core.cmp.Ord.LtAgrees ordInst)
    (s : Slice T) (f : F) (key : T → K)
    (hf : ∀ a ∈ s.val, fnInst.call_mut f a = ok (key a, f)) :
    ∃ s', core.slice.Slice.sort_unstable_by_key fnInst ordInst s f = ok s' ∧
      List.Perm s'.val s.val ∧
      List.Pairwise (fun a b => ordInst.cmp (key a) (key b) ≠ ok Ordering.gt) s'.val := by
  let c : K → K → Ordering := fun a b => Classical.choose (hK.1 a b)
  have hc : ∀ a b, ordInst.cmp a b = ok (c a b) := fun a b => Classical.choose_spec (hK.1 a b)
  have h1 : ∀ a b, c a b = Ordering.gt ↔ c b a = Ordering.lt := fun a b => by
    have := hK.2.1 a b
    rw [hc, hc] at this
    simpa using this
  obtain ⟨s', hs', hperm, hsort⟩ := MercVerified.Model.sortModel_spec (fun a b => do
      let ka ← fnInst.call_mut f a
      let kb ← fnInst.call_mut f b
      ordInst.partialOrdInst.lt ka.1 kb.1) s
    (fun a b => decide (c (key a) (key b) = Ordering.lt))
    (fun a ha b hb => by simp only [hf a ha, hf b hb, Std.bind_ok, hlt (key a) (key b) _ (hc (key a) (key b))])
    (MercVerified.Model.strictWeak_of_preorder (fun a b => c (key a) (key b)) s.val
      (fun a _ b _ => h1 (key a) (key b))
      (fun a _ b _ d _ hab hbd => by
        have := hK.2.2 (key a) (key b) (key d)
        rw [hc, hc, hc] at this
        simpa using this (by simpa using hab) (by simpa using hbd)))
  refine ⟨s', hs', hperm, hsort.imp fun {a b} hab => ?_⟩
  rw [hc]
  simpa using MercVerified.Model.not_lt_swap (fun a b => c (key a) (key b)) (h1 (key a) (key b)) hab

/-- `Ord for Vec<T>` is the lexicographic order of the elements, in which a proper prefix is
smaller, for an element order whose `cmp` never fails and computes `c`. -/
theorem alloc.vec.Vec.cmp_spec
    {T : Type} (A : Type) (I : core.cmp.Ord T) (c : T → T → Ordering)
    (hc : ∀ a b, I.cmp a b = ok (c a b)) (v w : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreCmpOrd.cmp A I v w = ok (List.compareLex c v.val w.val) :=
  MercVerified.Model.listCmpM_eq I.cmp c hc v.val w.val

/-- Tuple equality: `(a₁, b₁) == (a₂, b₂)` is `a₁ == a₂ && b₁ == b₂` (short-circuiting). -/
theorem Pair.Insts.CoreCmpPartialEqPair.eq_spec {U T : Type}
    (iU : core.cmp.PartialEq U U) (iT : core.cmp.PartialEq T T) (a₁ a₂ : U) (b₁ b₂ : T) :
    Pair.Insts.CoreCmpPartialEqPair.eq iU iT (a₁, b₁) (a₂, b₂) =
      (do let x ← iU.eq a₁ a₂
          if x then iT.eq b₁ b₂ else ok false) := rfl

/-- Tuple ordering is lexicographic: compare the first components, and only when they are equal
the second ones. -/
theorem Pair.Insts.CoreCmpOrd.cmp_spec {U T : Type}
    (iU : core.cmp.Ord U) (iT : core.cmp.Ord T) (a₁ a₂ : U) (b₁ b₂ : T) :
    Pair.Insts.CoreCmpOrd.cmp iU iT (a₁, b₁) (a₂, b₂) =
      (do let o ← iU.cmp a₁ a₂
          if o = Ordering.eq then iT.cmp b₁ b₂ else ok o) := rfl

/-- Tuple `partial_cmp` is lexicographic, through the components' `partial_cmp`. -/
theorem Pair.Insts.CoreCmpPartialOrdPair.partial_cmp_spec {U T : Type}
    (iU : core.cmp.PartialOrd U U) (iT : core.cmp.PartialOrd T T) (a₁ a₂ : U) (b₁ b₂ : T) :
    Pair.Insts.CoreCmpPartialOrdPair.partial_cmp iU iT (a₁, b₁) (a₂, b₂) =
      (do let o ← iU.partial_cmp a₁ a₂
          if o = some Ordering.eq then iT.partial_cmp b₁ b₂ else ok o) := rfl

/-! ### `SmallVec` -/

/-- The elements of a `SmallVec`, in order. -/
def smallvec.SmallVec.toList {A T : Type} (v : smallvec.SmallVec A T) : List T := v.val

theorem smallvec.SmallVec.new_spec {A T : Type} (I : smallvec.Array A T) :
    ∃ v, smallvec.SmallVec.new I = ok v ∧ smallvec.SmallVec.toList v = [] :=
  ⟨_, rfl, rfl⟩

theorem smallvec.SmallVec.push_spec {A T : Type} (I : smallvec.Array A T)
    (v : smallvec.SmallVec A T) (x : T)
    (h : (smallvec.SmallVec.toList v).length < Std.Usize.max) :
    ∃ v', smallvec.SmallVec.push I v x = ok v' ∧
      smallvec.SmallVec.toList v' = smallvec.SmallVec.toList v ++ [x] :=
  ⟨_, by unfold smallvec.SmallVec.toList at h; simp only [smallvec.SmallVec.push, if_pos h]; rfl, rfl⟩

theorem smallvec.SmallVec.deref_spec {A T : Type} (I : smallvec.Array A T)
    (v : smallvec.SmallVec A T) (h : (smallvec.SmallVec.toList v).length ≤ Std.Usize.max) :
    ∃ s, smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref I v = ok s ∧
      s.val = smallvec.SmallVec.toList v :=
  ⟨Slice.from v.val h, by unfold smallvec.SmallVec.toList at h; simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, dif_pos h],
    Slice.from_val _ _⟩

theorem smallvec.SmallVec.len_spec {A T : Type} (I : smallvec.Array A T)
    (v : smallvec.SmallVec A T) (h : (smallvec.SmallVec.toList v).length ≤ Std.Usize.max) :
    ∃ l, smallvec.SmallVec.len I v = ok l ∧ l.val = (smallvec.SmallVec.toList v).length := by
  unfold smallvec.SmallVec.toList at h ⊢
  exact ⟨_, by simp only [smallvec.SmallVec.len, dif_pos h]; rfl, by simp⟩

theorem smallvec.SmallVec.from_usize_spec {A : Type} (I : smallvec.Array A Std.Usize)
    (s : Slice Std.Usize) :
    ∃ v, smallvec.SmallVec.Insts.CoreConvertFromSharedASlice.from I core.clone.CloneUsize s = ok v ∧
      smallvec.SmallVec.toList v = s.val :=
  ⟨_, by rw [smallvec.SmallVec.Insts.CoreConvertFromSharedASlice.from,
    MercVerified.Model.mapM_ok _ (fun a => rfl)]; simp only [Std.bind_ok]; try rfl, rfl⟩

theorem smallvec.SmallVec.clone_usize_spec {A : Type} (I : smallvec.Array A Std.Usize)
    (v : smallvec.SmallVec A Std.Usize) :
    ∃ v', smallvec.SmallVec.Insts.CoreCloneClone.clone I core.clone.CloneUsize v = ok v' ∧
      smallvec.SmallVec.toList v' = smallvec.SmallVec.toList v :=
  ⟨_, by rw [smallvec.SmallVec.Insts.CoreCloneClone.clone,
    MercVerified.Model.mapM_ok _ (fun a => rfl)]; simp only [Std.bind_ok]; try rfl, rfl⟩

theorem smallvec.SmallVec.partialEq_usize_spec {A B : Type} (I : smallvec.Array A Std.Usize)
    (J : smallvec.Array B Std.Usize) (v : smallvec.SmallVec A Std.Usize)
    (w : smallvec.SmallVec B Std.Usize) :
    smallvec.SmallVec.Insts.CoreCmpPartialEqSmallVec.eq I J core.cmp.PartialEqUsize v w =
      ok (decide (smallvec.SmallVec.toList v = smallvec.SmallVec.toList w)) := by
  show MercVerified.Model.sliceEq _ v.val w.val = ok (decide (v.val = w.val))
  unfold MercVerified.Model.sliceEq
  split
  · exact MercVerified.Model.listEqM_eq _ (fun a b => by simp) _ _
  · next h => rw [decide_eq_false (fun e => h (congrArg List.length e))]

theorem smallvec.SmallVec.cmp_usize_spec {A : Type} (I : smallvec.Array A Std.Usize)
    (v w : smallvec.SmallVec A Std.Usize) :
    smallvec.SmallVec.Insts.CoreCmpOrd.cmp I core.cmp.OrdUsize v w =
      ok (compare ((smallvec.SmallVec.toList v).map (·.val))
        ((smallvec.SmallVec.toList w).map (·.val))) := by
  rw [smallvec.SmallVec.Insts.CoreCmpOrd.cmp,
    MercVerified.Model.listCmpM_eq core.cmp.OrdUsize.cmp (fun a b => compare a.val b.val)
      (fun a b => rfl)]
  congr 1
  simp only [smallvec.SmallVec.toList, List.compare_eq_compareLex]
  generalize v.val = l; generalize w.val = l'
  induction l generalizing l' with
  | nil => cases l' <;> rfl
  | cons a xs ih =>
    cases l' with
    | nil => rfl
    | cons b bs => simp [List.compareLex_cons_cons, ih]

/-! ### `lt` agrees with `cmp` -/

theorem core.cmp.Ord.ltAgrees_of_partialAgrees {T : Type _} (I : core.cmp.Ord T)
    (hdef : I.partialOrdInst.lt = core.cmp.PartialOrd.lt_body I.partialOrdInst.partial_cmp)
    (h : core.cmp.Ord.PartialAgrees I) : core.cmp.Ord.LtAgrees I := by
  intro a b o ho
  rw [hdef, core.cmp.PartialOrd.lt_body, h a b o ho]
  cases o <;> simp [Std.bind_ok, Std.bind_tc_ok]

theorem core.cmp.OrdUsize_partialAgrees : core.cmp.Ord.PartialAgrees core.cmp.OrdUsize := by
  intro a b o ho
  have : o = compare a.val b.val := (Result.ok_injective ho).symm
  subst this
  simp [core.cmp.OrdUsize, core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.partial_cmp]

theorem core.cmp.OrdUsize_ltAgrees : core.cmp.Ord.LtAgrees core.cmp.OrdUsize := by
  intro a b o ho
  have : o = compare a.val b.val := (Result.ok_injective ho).symm
  subst this
  simp [core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt, compare_lt_iff_lt]


/-! ### Terms and rules -/

namespace MercVerified.Model

theorem transCmpComap {α β : Type} (c : β → β → Ordering) [Std.TransCmp c] (f : α → β) :
    Std.TransCmp (fun a b => c (f a) (f b)) where
  eq_swap := Std.OrientedCmp.eq_swap
  isLE_trans := Std.TransCmp.isLE_trans

/-- The order on terms is a linear order. -/
theorem exprCmp_transCmp : Std.TransCmp exprCmp := by
  letI := exprOrder
  exact inferInstanceAs (Std.TransCmp (compare : merc_data.data_expression.inner.DataExpression →
    merc_data.data_expression.inner.DataExpression → Ordering))

/-- Terms are equal in the order on terms exactly when they are the same term. -/
theorem exprCmp_eq_iff (a b : merc_data.data_expression.inner.DataExpression) :
    exprCmp a b = Ordering.eq ↔ a = b := by
  letI := exprOrder
  exact compare_eq_iff_eq

theorem boolCmp_transCmp : Std.TransCmp boolCmp :=
  transCmpComap (compare : ℕ → ℕ → Ordering) Bool.toNat

theorem conditionCmp_transCmp : Std.TransCmp conditionCmp := by
  have := exprCmp_transCmp
  have := boolCmp_transCmp
  exact @Std.instTransCmpCompareLex _ _ _
    (transCmpComap exprCmp fun a : merc_sabre.rewrite_specification.Condition => a.lhs)
    (@Std.instTransCmpCompareLex _ _ _
      (transCmpComap exprCmp fun a : merc_sabre.rewrite_specification.Condition => a.rhs)
      (transCmpComap boolCmp fun a : merc_sabre.rewrite_specification.Condition => a.equality))

theorem ruleCmp_transCmp : Std.TransCmp ruleCmp := by
  have := exprCmp_transCmp
  have := conditionCmp_transCmp
  exact @Std.instTransCmpCompareLex _ _ _
    (transCmpComap (List.compareLex conditionCmp)
      fun a : merc_sabre.rewrite_specification.Rule => a.conditions.val)
    (@Std.instTransCmpCompareLex _ _ _
      (transCmpComap exprCmp fun a : merc_sabre.rewrite_specification.Rule => a.lhs)
      (transCmpComap exprCmp fun a : merc_sabre.rewrite_specification.Rule => a.rhs))

/-- A linear comparison is a total preorder in the sense of `sort_unstable_by`. -/
theorem isTotalPreorder_of_transCmp {T : Type} (c : T → T → Ordering) [Std.TransCmp c] :
    Ordering.IsTotalPreorder c :=
  ⟨fun _ _ => Std.OrientedCmp.gt_iff_lt, fun _ _ _ => Std.TransCmp.le_trans⟩

end MercVerified.Model

theorem merc_data.data_expression.inner.DataFunctionSymbol.copy_spec
    (g : merc_data.data_expression.inner.DataFunctionSymbol) :
    merc_data.data_expression.inner.DataFunctionSymbol.copy g = ok g := rfl

theorem merc_data.data_expression.inner.DataExpression.clone_spec
    (e : merc_data.data_expression.inner.DataExpression) :
    merc_data.data_expression.inner.DataExpression.Insts.CoreCloneClone.clone e = ok e := rfl

theorem merc_data.data_expression.inner.DataExpression.cmp_spec
    (a b : merc_data.data_expression.inner.DataExpression) :
    merc_data.data_expression.inner.DataExpression.Insts.CoreCmpOrd.cmp a b =
      ok (MercVerified.Model.exprCmp a b) := rfl

theorem merc_data.data_expression.inner.DataExpression.eq_spec
    (a b : merc_data.data_expression.inner.DataExpression) :
    merc_data.data_expression.inner.DataExpression.Insts.CoreCmpPartialEqDataExpression.eq a b =
      ok (decide (a = b)) := rfl

theorem merc_data.data_expression.inner.DataFunctionSymbolRef.eq_spec
    (r r' : merc_data.data_expression.inner.DataFunctionSymbolRef) :
    merc_data.data_expression.inner.DataFunctionSymbolRef.Insts.CoreCmpPartialEqDataFunctionSymbolRef.eq
      r r' = ok (decide (r = r')) := rfl

/-- `data_function_symbol` returns `ok f` on `.sym f` and `.app (.sym f) args`, and panics
    on all other `DataExpression` forms (variables, binders, applications with non-symbol head). -/
theorem merc_data.data_expression.inner.DataExpression.data_function_symbol_spec
    (e : merc_data.data_expression.inner.DataExpression) :
    merc_data.data_expression.inner.DataExpression.data_function_symbol e =
      match e with
      | .app (.sym f) _ => ok f
      | .sym f => ok f
      | _ => fail .panic := rfl

/-- `data_function_symbol` of a function symbol, or of an application of one, is that symbol. -/
theorem merc_data.data_expression.inner.DataExpression.data_function_symbol_sym
    (f : merc_data.data_expression.inner.DataFunctionSymbol) :
    merc_data.data_expression.inner.DataExpression.data_function_symbol (.sym f) = ok f := rfl

theorem merc_data.data_expression.inner.DataExpression.data_function_symbol_app
    (f : merc_data.data_expression.inner.DataFunctionSymbol)
    (args : List merc_data.data_expression.inner.DataExpression) :
    merc_data.data_expression.inner.DataExpression.data_function_symbol (.app (.sym f) args) =
      ok f := rfl

/-- `data_arguments_vec` of an application is its arguments. -/
theorem merc_sabre.set_automaton.automaton.data_arguments_vec_app
    (h : merc_data.data_expression.inner.DataExpression)
    (args : List merc_data.data_expression.inner.DataExpression)
    (hlen : args.length ≤ Std.Usize.max) :
    merc_sabre.set_automaton.automaton.data_arguments_vec (.app h args) =
      ok (alloc.vec.Vec.from args hlen) := by
  simp [merc_sabre.set_automaton.automaton.data_arguments_vec, hlen]

theorem merc_sabre.set_automaton.automaton.data_arguments_vec_sym
    (f : merc_data.data_expression.inner.DataFunctionSymbol) :
    merc_sabre.set_automaton.automaton.data_arguments_vec (.sym f) =
      ok (alloc.vec.Vec.from [] (by simp)) := rfl

theorem merc_sabre.rewrite_specification.Rule.clone_spec (r : merc_sabre.rewrite_specification.Rule) :
    merc_sabre.rewrite_specification.Rule.Insts.CoreCloneClone.clone r = ok r := rfl

theorem merc_sabre.rewrite_specification.Rule.eq_spec (a b : merc_sabre.rewrite_specification.Rule) :
    merc_sabre.rewrite_specification.Rule.Insts.CoreCmpPartialEqRule.eq a b =
      ok (decide (a = b)) := rfl

theorem merc_sabre.rewrite_specification.Rule.cmp_spec (a b : merc_sabre.rewrite_specification.Rule) :
    merc_sabre.rewrite_specification.Rule.Insts.CoreCmpOrd.cmp a b =
      ok (MercVerified.Model.ruleCmp a b) := rfl

/-- `FxBuildHasher::default` always succeeds (`lib.rs:344`). -/
theorem rustc_hash.FxBuildHasher.default_spec :
    ∃ s, rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default = ok s :=
  ⟨(), rfl⟩

/-! ### Irreducibility of External models

All External function models and non-structural model helpers are marked `@[irreducible]` after
their spec theorems so downstream `Proofs/` and `MercVerifiedTest/` files cannot silently unfold
them (they must go through spec theorems in `FunsExternal.lean` or `FunsExternalSpecs.lean`). -/

attribute [irreducible]
  Usize.Insts.CoreHashHash.hash
  Pair.Insts.CoreHashHash.hash
  core.slice.Slice.sort_unstable
  core.slice.Slice.sort_unstable_by
  core.slice.Slice.sort_unstable_by_key
  Pair.Insts.CoreCmpPartialEqPair.ne
  Pair.Insts.CoreCmpPartialEqPair.eq
  Pair.Insts.CoreCmpPartialOrdPair.partial_cmp
  Pair.Insts.CoreCmpOrd.cmp
  std.collections.hash.map.HashMap.get_key_value
  std.collections.hash.map.HashMap.insert
  std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
  std.collections.hash.set.HashSet.clear
  std.collections.hash.set.HashSet.contains
  std.collections.hash.set.HashSet.insert
  alloc.vec.Vec.pop
  alloc.vec.Vec.clear
  alloc.vec.Vec.resize_with
  alloc.vec.Vec.dedup
  alloc.vec.Vec.Insts.CoreHashHash.hash
  alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
  alloc.vec.Vec.Insts.CoreCmpOrd.cmp
  alloc.vec.Vec.Insts.CoreDefaultDefault.default
  merc_collections.compressed_vec.ByteCompressedVec.new
  merc_collections.compressed_vec.ByteCompressedVec.push
  merc_collections.compressed_vec.ByteCompressedVec.index
  merc_collections.compressed_vec.ByteCompressedVec.len
  Usize.Insts.Merc_collectionsCompressed_vecCompressedEntry.bytes_required
  Usize.Insts.Merc_collectionsCompressed_vecCompressedEntry.from_bytes
  Usize.Insts.Merc_collectionsCompressed_vecCompressedEntry.to_bytes
  merc_utilities.tagged_index.TagIndex.Insts.Merc_collectionsCompressed_vecCompressedEntry.from_bytes
  merc_utilities.tagged_index.TagIndex.Insts.Merc_collectionsCompressed_vecCompressedEntry.bytes_required
  merc_utilities.tagged_index.TagIndex.Insts.Merc_collectionsCompressed_vecCompressedEntry.to_bytes
  merc_data.data_expression.inner.DataFunctionSymbol.copy
  merc_data.data_expression.inner.DataExpression.Insts.CoreCloneClone.clone
  merc_data.data_expression.inner.DataExpression.Insts.CoreCmpOrd.cmp
  merc_data.data_expression.inner.DataExpression.Insts.CoreCmpPartialEqDataExpression.eq
  merc_data.data_expression.inner.DataFunctionSymbolRef.Insts.CoreCmpPartialEqDataFunctionSymbolRef.eq
  merc_data.data_expression.inner.DataExpression.Insts.Merc_atermAtermTerm.shared
  merc_data.data_expression.inner.DataExpression.Insts.Merc_atermAtermTerm.borrow
  merc_data.data_expression.inner.DataExpression.data_function_symbol
  merc_data.data_terms.is_data_variable
  merc_io.progress.TimeProgress.print
  merc_reduction.block_partition.Block.assert_consistent
  merc_reduction.block_partition.BlockPartition.assert_consistent
  merc_utilities.timing.Timing.measure
  rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default
  rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.build_hasher
  rustc_hash.FxHasher.Insts.CoreHashHasher.finish
  rustc_hash.FxHasher.Insts.CoreHashHasher.write
  merc_utilities.tagged_index.TagIndex.Insts.CoreHashHash.hash
  merc_reduction.signature_refinement.new_worklist_progress
  merc_sabre.rewrite_specification.Rule.Insts.CoreCloneClone.clone
  merc_sabre.rewrite_specification.Rule.Insts.CoreCmpPartialEqRule.eq
  merc_sabre.rewrite_specification.Rule.Insts.CoreCmpOrd.cmp
  ArrayT4.Insts.SmallvecArray.size
  smallvec.SmallVec.Insts.CoreCloneClone.clone
  smallvec.SmallVec.Insts.CoreCmpOrd.cmp
  smallvec.SmallVec.Insts.CoreCmpPartialEqSmallVec.eq
  smallvec.SmallVec.new
  smallvec.SmallVec.push
  merc_sabre.set_automaton.automaton.data_arguments_vec
  smallvec.SmallVec.len
  smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
  smallvec.SmallVec.Insts.CoreConvertFromSharedASlice.from
  MercVerified.Model.listEqM
  MercVerified.Model.sliceEq
  MercVerified.Model.listCmpM
  MercVerified.Model.sortModel
  MercVerified.Model.exprOrder
  MercVerified.Model.exprCmp
  MercVerified.Model.boolCmp
  MercVerified.Model.conditionCmp
  MercVerified.Model.ruleCmp
  MercVerified.Model.usizeBytes
  MercVerified.Model.fxFinish
  MercVerified.Model.makeHash
  MercVerified.Model.findElem
  MercVerified.Model.dedupFrom
  MercVerified.Model.dedupM
  MercVerified.Model.callN
  MercVerified.Model.usizeToBytes
  MercVerified.Model.usizeFromBytes
