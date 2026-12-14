module

public import MercVerified.Code.Funs
public import Aeneas.Std.WP
import all Aeneas.Std.SliceIter
import all Aeneas.Std.Slice

@[expose] public section

/-!
# `for x in s.iter_mut() { *x = g(*x) }` loops whose result is the iterator and its back function

Aeneas's `core.slice.iter.IterMut.loop_updateBody.spec` covers loops that return the updated
iterator. When such a loop is nested inside another one, Aeneas returns the final iterator and the
back function separately (`PairBody` below), and the caller applies one to the other. The lemma here
is the same statement for that shape, phrased on lists, so that it needs no `Inhabited` instance
for the element type.

Machine-generated; may be freely edited or regenerated (see AGENTS.md).
-/

open Aeneas Aeneas.Std WP Result ControlFlow

namespace MercVerified.Sabre.Proofs

/-- The body of `for x in it { *x = g(*x) }` when the loop returns the iterator and the back
function. -/
def PairBody {T : Type} (g : T → Result T) (it : core.slice.iter.IterMut T)
    (back : core.slice.iter.IterMut T → core.slice.iter.IterMut T) :
    Result (ControlFlow
      (core.slice.iter.IterMut T × (core.slice.iter.IterMut T → core.slice.iter.IterMut T))
      (core.slice.iter.IterMut T × (core.slice.iter.IterMut T → core.slice.iter.IterMut T))) := do
  let (o, it1, next_back) ← core.slice.iter.IteratorIterMut.next it
  match o with
  | none => ok (done (it1, fun im => let im1 := next_back im none
                                     back im1))
  | some x =>
    let x1 ← g x
    ok (cont (it1, fun im => let im1 := next_back im (some x1)
                             back im1))

/-- The invariant: the iterator ranges over `a`, the elements before the index have been replaced
by `d`, related elementwise by `R`, and the back function writes `d` and leaves the rest. -/
def PairInv {T : Type} (a : List T) (R : T → T → Prop)
    (p : core.slice.iter.IterMut T × (core.slice.iter.IterMut T → core.slice.iter.IterMut T)) :
    Prop :=
  p.1.slice.val = a ∧ p.1.i ≤ a.length ∧ ∃ d, List.Forall₂ R (a.take p.1.i) d ∧
    ∀ it' : core.slice.iter.IterMut T, it'.slice.val.length = a.length →
      (p.2 it').slice.val = d ++ it'.slice.val.drop p.1.i

theorem pair_loop_spec {T : Type} (g : T → Result T) (R : T → T → Prop)
    (it : core.slice.iter.IterMut T) (hi : it.i = 0)
    (hg : ∀ x ∈ it.slice.val, g x ⦃ y => R x y ⦄) :
    loop (fun (p : core.slice.iter.IterMut T ×
        (core.slice.iter.IterMut T → core.slice.iter.IterMut T)) =>
      PairBody g p.1 p.2) (it, fun im => im) ⦃ r =>
        List.Forall₂ R it.slice.val (r.2 r.1).slice.val ⦄ := by
  apply loop.spec_decr_nat (fun p => it.slice.val.length - p.1.i) (PairInv it.slice.val R)
  · rintro ⟨it0, back⟩ ⟨hs, hle, d, hd, hb⟩
    dsimp only at hs hle hb hd
    unfold PairBody core.slice.iter.IteratorIterMut.next
    by_cases h : it0.i < it0.slice.len
    · have hlt : it0.i < it.slice.val.length := by rw [← hs]; simpa using h
      rw [dite_eq_left h]
      simp only [Std.bind_ok]
      have hx : it0.slice[it0.i] ∈ it.slice.val := by
        rw [← hs]; exact List.getElem_mem _
      apply WP.spec_bind (hg _ hx)
      intro x1 hx1
      simp only [WP.spec_ok]
      refine ⟨⟨hs, by simpa using hlt, d ++ [x1], ?_, fun it' hl => ?_⟩, by omega⟩
      · have he : it0.slice[it0.i] = it.slice.val[it0.i] := by
          simp only [← hs]; rfl
        rw [List.take_succ_eq_append_getElem hlt, ← he]
        exact List.rel_append hd (List.Forall₂.cons hx1 List.Forall₂.nil)
      · dsimp only
        rw [hb _ (by simpa [Slice.setAtNat, Slice.from_val] using hl)]
        simp only [Slice.setAtNat, List.append_assoc, List.singleton_append]
        congr 1
        have hl' : it0.i < it'.slice.val.length := by omega
        rw [Slice.from_val]
        rw [List.set_eq_take_append_cons_drop, ite_eq_left hl', List.drop_left' (by simp; omega)]
    · rw [dite_eq_right h]
      simp only [Std.bind_ok]
      apply (WP.spec_ok (x := (done (it0, fun im => back im)))).mpr
      show List.Forall₂ R it.slice.val (back it0).slice.val
      have hge : it.slice.val.length ≤ it0.i := by rw [← hs]; simpa using h
      have heq : it0.i = it.slice.val.length := by omega
      rw [hb it0 (by rw [hs])]
      rw [heq, List.take_length] at hd
      simpa [hs, heq] using hd
  · exact ⟨rfl, by simp [hi], [], by simp [hi], fun it' _ => by simp [hi]⟩

/-- `pair_loop_spec` for the shape of Aeneas's `core.slice.iter.IterMut.updateBody`, which returns
the updated iterator, phrased on lists. -/
theorem update_loop_spec {T : Type} (g : T → Result T) (R : T → T → Prop)
    (it : core.slice.iter.IterMut T) (hi : it.i = 0)
    (hg : ∀ x ∈ it.slice.val, g x ⦃ y => R x y ⦄) :
    loop (fun (p : core.slice.iter.IterMut T ×
        (core.slice.iter.IterMut T → core.slice.iter.IterMut T)) =>
      core.slice.iter.IterMut.updateBody g p.1 p.2) (it, fun im => im) ⦃ r =>
        List.Forall₂ R it.slice.val r.slice.val ⦄ := by
  apply loop.spec_decr_nat (fun p => it.slice.val.length - p.1.i) (PairInv it.slice.val R)
  · rintro ⟨it0, back⟩ ⟨hs, hle, d, hd, hb⟩
    dsimp only at hs hle hb hd
    unfold core.slice.iter.IterMut.updateBody core.slice.iter.IteratorIterMut.next
    by_cases h : it0.i < it0.slice.len
    · have hlt : it0.i < it.slice.val.length := by rw [← hs]; simpa using h
      rw [dite_eq_left h]
      simp only [Std.bind_ok]
      have hx : it0.slice[it0.i] ∈ it.slice.val := by
        rw [← hs]; exact List.getElem_mem _
      apply WP.spec_bind (hg _ hx)
      intro x1 hx1
      simp only [WP.spec_ok]
      refine ⟨⟨hs, by simpa using hlt, d ++ [x1], ?_, fun it' hl => ?_⟩, by omega⟩
      · have he : it0.slice[it0.i] = it.slice.val[it0.i] := by
          simp only [← hs]; rfl
        rw [List.take_succ_eq_append_getElem hlt, ← he]
        exact List.rel_append hd (List.Forall₂.cons hx1 List.Forall₂.nil)
      · dsimp only
        rw [hb _ (by simpa [Slice.setAtNat, Slice.from_val] using hl)]
        simp only [Slice.setAtNat, List.append_assoc, List.singleton_append]
        congr 1
        have hl' : it0.i < it'.slice.val.length := by omega
        rw [Slice.from_val]
        rw [List.set_eq_take_append_cons_drop, ite_eq_left hl', List.drop_left' (by simp; omega)]
    · rw [dite_eq_right h]
      simp only [Std.bind_ok]
      apply (WP.spec_ok (x := (done (back it0) : ControlFlow (core.slice.iter.IterMut T ×
        (core.slice.iter.IterMut T → core.slice.iter.IterMut T)) _))).mpr
      show List.Forall₂ R it.slice.val (back it0).slice.val
      have hge : it.slice.val.length ≤ it0.i := by rw [← hs]; simpa using h
      have heq : it0.i = it.slice.val.length := by omega
      rw [hb it0 (by rw [hs])]
      rw [heq, List.take_length] at hd
      simpa [hs, heq] using hd
  · exact ⟨rfl, by simp [hi], [], by simp [hi], fun it' _ => by simp [hi]⟩

/-- The body of `for x in it { acc = f(x, acc) }` over a shared slice iterator. -/
def FoldBody {T U : Type} (f : T → U → Result U) (it : core.slice.iter.Iter T) (u : U) :
    Result (ControlFlow (core.slice.iter.Iter T × U) U) := do
  let (o, it1) ← core.slice.iter.IteratorSliceIter.next it
  match o with
  | none => ok (done u)
  | some x => do
    let u1 ← f x u
    ok (cont (it1, u1))

/-- A fold over a fresh shared slice iterator establishes `Inv` of the whole slice, given that
each step extends it from a prefix to the next one. -/
theorem fold_loop_spec {T U : Type} (f : T → U → Result U) (Inv : List T → U → Prop)
    (it : core.slice.iter.Iter T) (hi : it.i = 0) (u0 : U) (h0 : Inv [] u0)
    (hf : ∀ j (hj : j < it.slice.val.length) u, Inv (it.slice.val.take j) u →
      f it.slice.val[j] u ⦃ u' => Inv (it.slice.val.take (j + 1)) u' ⦄) :
    loop (fun (p : core.slice.iter.Iter T × U) => FoldBody f p.1 p.2) (it, u0) ⦃ u =>
      Inv it.slice.val u ⦄ := by
  apply loop.spec_decr_nat (fun p => it.slice.val.length - p.1.i)
    (fun p => p.1.slice = it.slice ∧ p.1.i ≤ it.slice.val.length ∧ Inv (it.slice.val.take p.1.i) p.2)
  · rintro ⟨⟨sl, i0⟩, u⟩ ⟨hs, hle, hinv⟩
    dsimp only at hs hle hinv
    subst hs
    unfold FoldBody core.slice.iter.IteratorSliceIter.next
    dsimp only
    by_cases h : i0 < it.slice.len
    · have hlt : i0 < it.slice.val.length := by simpa using h
      rw [dite_eq_left h]
      simp only [Std.bind_ok]
      apply WP.spec_bind (hf i0 hlt u hinv)
      intro u1 hu1
      simp only [WP.spec_ok]
      exact ⟨⟨trivial, by simpa using hlt, hu1⟩, by omega⟩
    · rw [dite_eq_right h]
      simp only [Std.bind_ok]
      apply (WP.spec_ok (x := (done u : ControlFlow (core.slice.iter.Iter T × U) U))).mpr
      show Inv it.slice.val u
      have hge : it.slice.val.length ≤ i0 := by simpa using h
      have heq : i0 = it.slice.val.length := by omega
      rw [heq, List.take_length] at hinv
      exact hinv
  · exact ⟨rfl, by simp [hi], by simpa [hi] using h0⟩

end MercVerified.Sabre.Proofs
