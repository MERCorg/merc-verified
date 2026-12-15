module

public import MercLib.Algorithms.Sigref.TopoSort
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Fintype.Card
import all MercLib.Util.Proofs.While_Proofs

@[expose] public section

/-!
# Proofs: the topological sort

Machine-generated; may be freely edited or regenerated (see AGENTS.md). -/

namespace MercLib.Sigref.Topo

open Relation

variable {n : ℕ}

private theorem pushSuccs_spec (m : Fin n → Option Mark) (ts D : List (Fin n)) (a : Bool) :
    (pushSuccs m ts D a).1 = (ts.filter (fun w => decide (m w = none))).reverse ++ D ∧
    ((pushSuccs m ts D a).2 = true ↔ a = true ∧ ∀ w ∈ ts, m w ≠ some Mark.temp) := by
  induction ts generalizing D a with
  | nil => simp [pushSuccs]
  | cons w ts ih =>
    cases hw : m w with
    | none =>
      obtain ⟨h1, h2⟩ := ih (w :: D) a
      simp only [pushSuccs, hw]
      refine ⟨?_, ?_⟩
      · rw [h1]; simp [hw]
      · rw [h2]; simp [hw]
    | some mk =>
      cases mk with
      | temp =>
        obtain ⟨h1, h2⟩ := ih D false
        simp only [pushSuccs, hw]
        refine ⟨?_, ?_⟩
        · rw [h1]; simp [hw]
        · rw [h2]; simp [hw]
      | perm =>
        obtain ⟨h1, h2⟩ := ih D a
        simp only [pushSuccs, hw]
        refine ⟨?_, ?_⟩
        · rw [h1]; simp [hw]
        · rw [h2]; simp [hw]

/-- The edge relation of the graph. -/
private def E (succ : Fin n → List (Fin n)) (a b : Fin n) : Prop := b ∈ succ a

/-- Reflexive-transitive closure of `step`. -/
private abbrev Runs (succ : Fin n → List (Fin n)) (c c' : Cfg n) : Prop :=
  ReflTransGen (fun a b => step succ a = some b) c c'

/-- The invariant of the finished states: they are exactly the `Permanent` ones, listed once, and
every successor of a finished state was finished before it. -/
private structure Good (succ : Fin n → List (Fin n)) (c : Cfg n) : Prop where
  perm : ∀ a, c.marks a = some Mark.perm ↔ a ∈ c.order
  nodup : c.order.Nodup
  closed : ∀ l1 a l2, c.order = l1 ++ a :: l2 → ∀ b ∈ succ a, b ∈ l1

/-- What a run preserves: the finishing order only grows, the `Temporary` states stay the same. -/
private structure Ext (c c' : Cfg n) : Prop where
  prefix_ : c.order <+: c'.order
  temp : ∀ t, c'.marks t = some Mark.temp ↔ c.marks t = some Mark.temp
  idx : c'.idx = c.idx

private theorem Ext.refl (c : Cfg n) : Ext c c := ⟨List.prefix_refl _, fun _ => Iff.rfl, rfl⟩

private theorem Ext.trans {c1 c2 c3 : Cfg n} (h1 : Ext c1 c2) (h2 : Ext c2 c3) : Ext c1 c3 :=
  ⟨h1.prefix_.trans h2.prefix_, fun t => (h2.temp t).trans (h1.temp t), h2.idx.trans h1.idx⟩

/-- The claim for the visit of `v`. -/
private def VisitStmt (succ : Fin n → List (Fin n)) (v : Fin n) : Prop :=
  ∀ (c : Cfg n) (D : List (Fin n)), c.depth = v :: D → Good succ c → c.acyc = true →
    (∀ t, c.marks t = some Mark.temp → TransGen (E succ) t v) →
    ∃ c', Runs succ c c' ∧ c'.depth = D ∧ Good succ c' ∧ Ext c c' ∧
      c'.marks v = some Mark.perm ∧ c'.acyc = true

private theorem closed_snoc (succ : Fin n → List (Fin n)) (o : List (Fin n)) (v : Fin n)
    (hc : ∀ l1 a l2, o = l1 ++ a :: l2 → ∀ b ∈ succ a, b ∈ l1) (hv : ∀ b ∈ succ v, b ∈ o) :
    ∀ l1 a l2, o ++ [v] = l1 ++ a :: l2 → ∀ b ∈ succ a, b ∈ l1 := by
  intro l1 a l2 h b hb
  rcases List.eq_nil_or_concat l2 with rfl | ⟨l2', z, rfl⟩
  · have h' : o ++ [v] = l1 ++ [a] := by simpa using h
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    subst h1
    have : a = v := by simpa using h2.symm
    subst this
    exact hv b hb
  · have h' : o ++ [v] = (l1 ++ a :: l2') ++ [z] := by simpa using h
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    exact hc l1 a l2' h1 b hb

private theorem cands {succ : Fin n → List (Fin n)} (_hA : Acyclic succ) (v : Fin n) (ih : ∀ w, E succ v w → VisitStmt succ w) :
    ∀ (cs : List (Fin n)), (∀ w ∈ cs, E succ v w) → ∀ (c : Cfg n) (D : List (Fin n)),
      c.depth = cs ++ D → Good succ c → c.acyc = true →
      (∀ t, c.marks t = some Mark.temp → t = v ∨ TransGen (E succ) t v) →
      ∃ c', Runs succ c c' ∧ c'.depth = D ∧ Good succ c' ∧ Ext c c' ∧
        (∀ w ∈ cs, c'.marks w = some Mark.perm) ∧ c'.acyc = true := by
  intro cs
  induction cs with
  | nil =>
    intro _ c D hd hg ha _
    exact ⟨c, ReflTransGen.refl, by simpa using hd, hg, Ext.refl c, by simp, ha⟩
  | cons w cs ihc =>
    intro hcs c D hd hg ha hT
    have hw : E succ v w := hcs w (List.mem_cons_self ..)
    have hd' : c.depth = w :: (cs ++ D) := by simpa using hd
    have hTw : ∀ t, c.marks t = some Mark.temp → TransGen (E succ) t w := by
      intro t ht
      rcases hT t ht with rfl | h
      · exact TransGen.single hw
      · exact h.tail hw
    obtain ⟨c1, hr1, hd1, hg1, hx1, hp1, ha1⟩ := ih w hw c (cs ++ D) hd' hg ha hTw
    obtain ⟨c2, hr2, hd2, hg2, hx2, hp2, ha2⟩ := ihc (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      c1 D hd1 hg1 ha1 (fun t ht => hT t ((hx1.temp t).1 ht))
    refine ⟨c2, hr1.trans hr2, hd2, hg2, hx1.trans hx2, ?_, ha2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hg2.perm x).2 (hx2.prefix_.subset ((hg1.perm x).1 hp1))
    · exact hp2 x hx

private theorem acyclic_wf {succ : Fin n → List (Fin n)} (hA : Acyclic succ) : WellFounded (fun b a : Fin n => TransGen (E succ) a b) := by
  have : IsTrans (Fin n) (fun b a : Fin n => TransGen (E succ) a b) :=
    ⟨fun a b c hab hbc => TransGen.trans hbc hab⟩
  have : Std.Irrefl (fun b a : Fin n => TransGen (E succ) a b) := ⟨fun a h => hA a h⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

private theorem step_none (succ : Fin n → List (Fin n)) (c : Cfg n) (x : Fin n) (D : List (Fin n))
    (hd : c.depth = x :: D) (hm : c.marks x = none) :
    step succ c = some { c with
      marks := Function.update c.marks x (some Mark.temp)
      depth := (pushSuccs (Function.update c.marks x (some Mark.temp)) (succ x) (x :: D) c.acyc).1
      acyc := (pushSuccs (Function.update c.marks x (some Mark.temp)) (succ x) (x :: D) c.acyc).2 } := by
  simp [step, hd, hm]

private theorem step_temp (succ : Fin n → List (Fin n)) (c : Cfg n) (x : Fin n) (D : List (Fin n))
    (hd : c.depth = x :: D) (hm : c.marks x = some Mark.temp) :
    step succ c = some {
      marks := Function.update c.marks x (some Mark.perm)
      depth := D
      order := c.order ++ [x]
      acyc := c.acyc
      idx := c.idx } := by
  simp [step, hd, hm]

private theorem step_perm (succ : Fin n → List (Fin n)) (c : Cfg n) (x : Fin n) (D : List (Fin n))
    (hd : c.depth = x :: D) (hm : c.marks x = some Mark.perm) :
    step succ c = some { c with depth := D } := by
  simp [step, hd, hm]

private theorem visit_all {succ : Fin n → List (Fin n)} (hA : Acyclic succ) : ∀ v, VisitStmt succ v := by
  intro v
  induction v using (acyclic_wf hA).induction with
  | _ v ih =>
  intro c D hd hg hacyc hT
  cases hm : c.marks v with
  | some mk =>
    cases mk with
    | temp => exact absurd (hT v hm) (hA v)
    | perm =>
      refine ⟨{ c with depth := D }, ReflTransGen.single (step_perm succ c v D hd hm), rfl,
        ⟨hg.perm, hg.nodup, hg.closed⟩, ⟨List.prefix_refl _, fun _ => Iff.rfl, rfl⟩, hm, hacyc⟩
  | none =>
    set marks' := Function.update c.marks v (some Mark.temp) with hmarks'
    obtain ⟨hpd, hpa⟩ := pushSuccs_spec marks' (succ v) (v :: D) c.acyc
    set cs := ((succ v).filter (fun w => decide (marks' w = none))).reverse with hcs
    have hcsE : ∀ w ∈ cs, E succ v w := by
      intro w hw
      rw [hcs, List.mem_reverse, List.mem_filter] at hw
      exact hw.1
    have hne : ∀ w ∈ succ v, w ≠ v := fun w hw h => hA v (by subst h; exact TransGen.single hw)
    have hm'w : ∀ w, w ≠ v → marks' w = c.marks w := fun w hw => by
      simp [hmarks', Function.update_of_ne hw]
    have hnoTemp : ∀ w ∈ succ v, c.marks w ≠ some Mark.temp := by
      intro w hw h
      exact hA v (TransGen.head hw (hT w h))
    have hacyc1 : (pushSuccs marks' (succ v) (v :: D) c.acyc).2 = true := by
      rw [hpa.2]
      refine ⟨hacyc, fun w hw => ?_⟩
      rw [hm'w w (hne w hw)]
      exact hnoTemp w hw
    set c1 : Cfg n := { c with
      marks := marks'
      depth := (pushSuccs marks' (succ v) (v :: D) c.acyc).1
      acyc := (pushSuccs marks' (succ v) (v :: D) c.acyc).2 } with hc1
    have hstep1 : step succ c = some c1 := step_none succ c v D hd hm
    have hvnot : v ∉ c.order := fun h => by
      have := (hg.perm v).2 h
      rw [hm] at this; cases this
    have hg1 : Good succ c1 := by
      refine ⟨fun a => ?_, hg.nodup, hg.closed⟩
      show marks' a = some Mark.perm ↔ a ∈ c.order
      by_cases hav : a = v
      · subst hav; simp [hmarks', hvnot]
      · rw [hm'w a hav]; exact hg.perm a
    have hd1 : c1.depth = cs ++ (v :: D) := hpd
    obtain ⟨c2, hr2, hd2, hg2, hx2, hp2, ha2⟩ := cands hA v (fun w hw => ih w (TransGen.single hw))
      cs hcsE c1 (v :: D) hd1 hg1 hacyc1 (by
        intro t ht
        by_cases htv : t = v
        · exact Or.inl htv
        · exact Or.inr (hT t (by rw [← hm'w t htv]; exact ht)))
    have hv2 : c2.marks v = some Mark.temp := (hx2.temp v).2 (by simp [c1, hmarks'])
    have hstep3 := step_temp succ c2 v D hd2 hv2
    set c3 : Cfg n := {
      marks := Function.update c2.marks v (some Mark.perm)
      depth := D
      order := c2.order ++ [v]
      acyc := c2.acyc
      idx := c2.idx } with hc3
    have hv2n : v ∉ c2.order := fun h => by
      have := (hg2.perm v).2 h
      rw [hv2] at this; cases this
    have hsucc : ∀ b ∈ succ v, b ∈ c2.order := by
      intro b hb
      rw [← hg2.perm]
      have hbv := hne b hb
      cases hmb : c.marks b with
      | none =>
        apply hp2
        rw [hcs, List.mem_reverse, List.mem_filter]
        exact ⟨hb, by simp [hm'w b hbv, hmb]⟩
      | some mk =>
        cases mk with
        | temp => exact absurd hmb (hnoTemp b hb)
        | perm =>
          exact (hg2.perm b).2 (hx2.prefix_.subset ((hg.perm b).1 hmb))
    have hg3 : Good succ c3 := by
      refine ⟨fun a => ?_, ?_, closed_snoc succ c2.order v hg2.closed hsucc⟩
      · show Function.update c2.marks v (some Mark.perm) a = some Mark.perm ↔ a ∈ c2.order ++ [v]
        by_cases hav : a = v
        · subst hav; simp
        · rw [Function.update_of_ne hav]; simp [hav, hg2.perm a]
      · show (c2.order ++ [v]).Nodup
        exact List.nodup_append.2 ⟨hg2.nodup, List.nodup_singleton v, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; intro h; exact hv2n (h ▸ ha)⟩
    refine ⟨c3, ReflTransGen.head hstep1 (hr2.tail hstep3), rfl, hg3, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · exact (List.prefix_refl c.order).trans (hx2.prefix_.trans (List.prefix_append _ _))
      · intro t
        show Function.update c2.marks v (some Mark.perm) t = some Mark.temp ↔ _
        by_cases htv : t = v
        · subst htv; simp [hm]
        · rw [Function.update_of_ne htv, hx2.temp t]
          show marks' t = some Mark.temp ↔ _
          rw [hm'w t htv]
      · exact hx2.idx
    · show Function.update c2.marks v (some Mark.perm) v = some Mark.perm
      simp
    · exact ha2

/-- The configurations between two roots of the outer loop. -/
private structure Root (succ : Fin n → List (Fin n)) (c : Cfg n) : Prop where
  depth : c.depth = []
  good : Good succ c
  acyc : c.acyc = true
  notemp : ∀ a, c.marks a ≠ some Mark.temp
  done : ∀ a : Fin n, a.val < c.idx → c.marks a = some Mark.perm

private theorem step_root (succ : Fin n → List (Fin n)) (c : Cfg n) (hd : c.depth = []) (h : c.idx < n)
    (hm : c.marks ⟨c.idx, h⟩ = none) :
    step succ c = some { c with depth := [⟨c.idx, h⟩], idx := c.idx + 1 } := by
  simp [step, hd, h, hm]

private theorem step_root_marked (succ : Fin n → List (Fin n)) (c : Cfg n) (hd : c.depth = [])
    (h : c.idx < n) (hm : c.marks ⟨c.idx, h⟩ ≠ none) :
    step succ c = some { c with idx := c.idx + 1 } := by
  simp [step, hd, h, hm]

private theorem step_end (succ : Fin n → List (Fin n)) (c : Cfg n) (hd : c.depth = []) (h : ¬ c.idx < n) :
    step succ c = none := by
  simp [step, hd, h]

private theorem root_init (succ : Fin n → List (Fin n)) : Root succ (init n) := by
  refine ⟨rfl, ⟨?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · intro a; simp [init]
  · simp [init]
  · intro l1 a l2 h; simp [init] at h
  · intro a; simp [init]
  · intro a ha; simp [init] at ha

private theorem root_progress {succ : Fin n → List (Fin n)} (hA : Acyclic succ) :
    ∀ k, k ≤ n → ∃ c, Runs succ (init n) c ∧ Root succ c ∧ c.idx = k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨init n, ReflTransGen.refl, ⟨rfl, ⟨?_, ?_, ?_⟩, rfl, ?_, ?_⟩, rfl⟩
    · intro a; simp [init]
    · simp [init]
    · intro l1 a l2 h; simp [init] at h
    · intro a; simp [init]
    · intro a ha; simp [init] at ha
  | succ k ih =>
    intro hk
    obtain ⟨c, hr, hroot, hidx⟩ := ih (by omega)
    have hkn : c.idx < n := by omega
    by_cases hm : c.marks ⟨c.idx, hkn⟩ = none
    · set c1 : Cfg n := { c with depth := [⟨c.idx, hkn⟩], idx := c.idx + 1 } with hc1
      have hs1 : step succ c = some c1 := step_root succ c hroot.depth hkn hm
      obtain ⟨c2, hr2, hd2, hg2, hx2, hp2, ha2⟩ := visit_all hA ⟨c.idx, hkn⟩ c1 [] rfl
        ⟨hroot.good.perm, hroot.good.nodup, hroot.good.closed⟩ hroot.acyc (fun t ht => absurd ht (hroot.notemp t))
      refine ⟨c2, (hr.tail hs1).trans hr2, ⟨hd2, hg2, ha2, ?_, ?_⟩, ?_⟩
      · intro a ha; exact hroot.notemp a ((hx2.temp a).1 ha)
      · intro a ha
        have hidx2 : c2.idx = c.idx + 1 := hx2.idx
        rw [hidx2] at ha
        by_cases hak : a.val < c.idx
        · exact (hg2.perm a).2 (hx2.prefix_.subset ((hroot.good.perm a).1 (hroot.done a hak)))
        · have : a = ⟨c.idx, hkn⟩ := Fin.ext (by simp; omega)
          subst this; exact hp2
      · rw [hx2.idx]; simp [hc1, hidx]
    · have hs1 := step_root_marked succ c hroot.depth hkn hm
      have hperm : c.marks ⟨c.idx, hkn⟩ = some Mark.perm := by
        cases h : c.marks ⟨c.idx, hkn⟩ with
        | none => exact absurd h hm
        | some mk => cases mk with
          | temp => exact absurd h (hroot.notemp _)
          | perm => rfl
      refine ⟨{ c with idx := c.idx + 1 }, hr.tail hs1, ⟨hroot.depth, ⟨hroot.good.perm, hroot.good.nodup,
        hroot.good.closed⟩, hroot.acyc, hroot.notemp, ?_⟩, by simp [hidx]⟩
      intro a ha
      show c.marks a = some Mark.perm
      by_cases hak : a.val < c.idx
      · exact hroot.done a hak
      · have : a = ⟨c.idx, hkn⟩ := Fin.ext (by simp at ha ⊢; omega)
        subst this; exact hperm

/-- **Correctness of the topological sort.** -/
private def TopoSortCorrect (succ : Fin n → List (Fin n)) : Prop :=
  Acyclic succ → ∀ c, Relation.ReflTransGen (fun a b => step succ a = some b) (init n) c →
    step succ c = none →
      c.acyc = true ∧ c.order.Nodup ∧ (∀ v, v ∈ c.order) ∧
      ∀ l1 a l2, c.order = l1 ++ a :: l2 → ∀ b ∈ succ a, b ∈ l1

private theorem topoSortCorrect (succ : Fin n → List (Fin n)) : TopoSortCorrect succ := by
  intro hA c hc hterm
  obtain ⟨cn, hrn, hroot, hidx⟩ := root_progress hA n le_rfl
  have hterm_n : step succ cn = none := step_end succ cn hroot.depth (by omega)
  have hru : Relator.RightUnique (fun a b => step succ a = some b) := by
    intro a b b' h h'; rw [h] at h'; exact Option.some.inj h'
  have hceq : c = cn := by
    rcases ReflTransGen.total_of_right_unique hru hc hrn with h | h
    · cases h using ReflTransGen.head_induction_on with
      | refl => rfl
      | head hab _ => rw [hterm] at hab; cases hab
    · cases h using ReflTransGen.head_induction_on with
      | refl => rfl
      | head hab _ => rw [hterm_n] at hab; cases hab
  subst hceq
  refine ⟨hroot.acyc, hroot.good.nodup, fun v => ?_, hroot.good.closed⟩
  exact (hroot.good.perm v).1 (hroot.done v (by rw [hidx]; exact v.2))

private theorem filter_none_update (marks : Fin n → Option Mark) (x : Fin n) (mk : Mark)
    (hx : marks x = none) :
    Finset.univ.filter (fun u => Function.update marks x (some mk) u = none) =
      (Finset.univ.filter (fun u => marks u = none)).erase x := by
  ext u
  by_cases hu : u = x
  · subst hu; simp [hx]
  · simp [hu]

private theorem filter_none_update_ne (marks : Fin n → Option Mark) (x : Fin n) (mk : Mark)
    (hx : marks x ≠ none) :
    Finset.univ.filter (fun u => Function.update marks x (some mk) u = none) =
      Finset.univ.filter (fun u => marks u = none) := by
  ext u
  by_cases hu : u = x
  · subst hu; simp [hx]
  · simp [Function.update_of_ne hu]

/-- **Termination of the topological sort.** -/
private def TopoSortTerminates (succ : Fin n → List (Fin n)) : Prop :=
  ∀ c c', step succ c = some c' → measure succ c' < measure succ c

private theorem topoSortTerminates (succ : Fin n → List (Fin n)) : TopoSortTerminates succ := by
  intro c c' h
  unfold step at h
  rcases hd : c.depth with _ | ⟨x, D⟩
  · rw [hd] at h
    simp only at h
    by_cases hi : c.idx < n
    · rw [dite_eq_left hi] at h
      by_cases hm : c.marks ⟨c.idx, hi⟩ = none
      · rw [ite_eq_left hm] at h
        cases h
        unfold measure
        simp [hd]
        omega
      · rw [ite_eq_right hm] at h
        cases h
        unfold measure
        simp [hd]
        omega
    · rw [dite_eq_right hi] at h; cases h
  · rw [hd] at h
    simp only at h
    cases hm : c.marks x with
    | none =>
      rw [hm] at h
      simp only at h
      cases h
      obtain ⟨hpd, -⟩ := pushSuccs_spec (Function.update c.marks x (some Mark.temp)) (succ x) (x :: D) c.acyc
      unfold measure
      simp only [hd]
      rw [filter_none_update c.marks x Mark.temp hm, hpd]
      have hmem : x ∈ Finset.univ.filter (fun u => c.marks u = none) := by simp [hm]
      rw [Finset.card_erase_of_mem hmem, ← Finset.add_sum_erase _ (fun u => (succ u).length) hmem]
      have hlen : ((succ x).filter (fun w => decide (Function.update c.marks x (some Mark.temp) w = none))).reverse.length
          ≤ (succ x).length := by
        simpa using List.length_filter_le _ _
      have hcard : 0 < (Finset.univ.filter (fun u => c.marks u = none)).card :=
        Finset.card_pos.2 ⟨x, hmem⟩
      simp only [List.length_append, List.length_cons]
      omega
    | some mk =>
      cases mk with
      | temp =>
        rw [hm] at h
        simp only at h
        cases h
        unfold measure
        simp only [hd]
        rw [filter_none_update_ne c.marks x Mark.perm (by simp [hm])]
        simp
      | perm =>
        rw [hm] at h
        simp only at h
        cases h
        unfold measure
        simp [hd]

private theorem step_idx_mono {succ : Fin n → List (Fin n)} {c c' : Cfg n} (h : step succ c = some c') :
    c.idx ≤ c'.idx := by
  unfold step at h
  rcases hd : c.depth with _ | ⟨x, D⟩
  · rw [hd] at h
    simp only at h
    by_cases hi : c.idx < n
    · rw [dite_eq_left hi] at h
      by_cases hm : c.marks ⟨c.idx, hi⟩ = none
      · rw [ite_eq_left hm] at h; cases h; simp
      · rw [ite_eq_right hm] at h; cases h; simp
    · rw [dite_eq_right hi] at h; cases h
  · rw [hd] at h
    simp only at h
    cases hm : c.marks x with
    | none => rw [hm] at h; simp only at h; cases h; rfl
    | some mk =>
      cases mk <;> (rw [hm] at h; simp only at h; cases h; rfl)

private theorem step_nil_idx {succ : Fin n → List (Fin n)} {c c' : Cfg n} (hd : c.depth = [])
    (h : step succ c = some c') : c'.idx = c.idx + 1 := by
  unfold step at h
  rw [hd] at h
  simp only at h
  by_cases hi : c.idx < n
  · rw [dite_eq_left hi] at h
    by_cases hm : c.marks ⟨c.idx, hi⟩ = none
    · rw [ite_eq_left hm] at h; cases h; rfl
    · rw [ite_eq_right hm] at h; cases h; rfl
  · rw [dite_eq_right hi] at h; cases h

private theorem runs_idx_mono {succ : Fin n → List (Fin n)} {c c' : Cfg n} (h : Runs succ c c') :
    c.idx ≤ c'.idx := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (step_idx_mono hs)

/-- Two configurations with an empty stack that are reached from one configuration and have the same
counter are equal. -/
private theorem unique_empty {succ : Fin n → List (Fin n)} {c a b : Cfg n} (ha : Runs succ c a)
    (hb : Runs succ c b) (hda : a.depth = []) (hdb : b.depth = []) (hi : a.idx = b.idx) : a = b := by
  have hru : Relator.RightUnique (fun x y => step succ x = some y) := by
    intro a b b' h h'; rw [h] at h'; exact Option.some.inj h'
  rcases ReflTransGen.total_of_right_unique hru ha hb with h | h
  · cases h using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hab hrest =>
      have h1 := step_nil_idx hda hab
      have h2 := runs_idx_mono hrest
      omega
  · cases h using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hab hrest =>
      have h1 := step_nil_idx hdb hab
      have h2 := runs_idx_mono hrest
      omega

/-- One iteration of the outer loop from a root configuration. -/
private theorem root_step {succ : Fin n → List (Fin n)} (hA : Acyclic succ) {c : Cfg n} (hroot : Root succ c)
    (hi : c.idx < n) : ∃ c2, Runs succ c c2 ∧ Root succ c2 ∧ c2.idx = c.idx + 1 := by
  by_cases hm : c.marks ⟨c.idx, hi⟩ = none
  · set c1 : Cfg n := { c with depth := [⟨c.idx, hi⟩], idx := c.idx + 1 } with hc1
    have hs1 : step succ c = some c1 := step_root succ c hroot.depth hi hm
    obtain ⟨c2, hr2, hd2, hg2, hx2, hp2, ha2⟩ := visit_all hA ⟨c.idx, hi⟩ c1 [] rfl
      ⟨hroot.good.perm, hroot.good.nodup, hroot.good.closed⟩ hroot.acyc
      (fun t ht => absurd ht (hroot.notemp t))
    refine ⟨c2, ReflTransGen.head hs1 hr2, ⟨hd2, hg2, ha2, ?_, ?_⟩, ?_⟩
    · intro a ha; exact hroot.notemp a ((hx2.temp a).1 ha)
    · intro a ha
      have hidx2 : c2.idx = c.idx + 1 := hx2.idx
      rw [hidx2] at ha
      by_cases hak : a.val < c.idx
      · exact (hg2.perm a).2 (hx2.prefix_.subset ((hroot.good.perm a).1 (hroot.done a hak)))
      · have : a = ⟨c.idx, hi⟩ := Fin.ext (by simp; omega)
        subst this; exact hp2
    · rw [hx2.idx]
  · have hs1 := step_root_marked succ c hroot.depth hi hm
    have hperm : c.marks ⟨c.idx, hi⟩ = some Mark.perm := by
      cases h : c.marks ⟨c.idx, hi⟩ with
      | none => exact absurd h hm
      | some mk => cases mk with
        | temp => exact absurd h (hroot.notemp _)
        | perm => rfl
    refine ⟨{ c with idx := c.idx + 1 }, ReflTransGen.head hs1 ReflTransGen.refl, ⟨hroot.depth,
      ⟨hroot.good.perm, hroot.good.nodup, hroot.good.closed⟩, hroot.acyc, hroot.notemp, ?_⟩, rfl⟩
    intro a ha
    show c.marks a = some Mark.perm
    by_cases hak : a.val < c.idx
    · exact hroot.done a hak
    · have : a = ⟨c.idx, hi⟩ := Fin.ext (by simp at ha ⊢; omega)
      subst this; exact hperm

/-! ## The loop `topoSort` is a run of `step` -/

/-- The configuration of the variables `(marks, order, acyc, depth)` of the inner loop. -/
private def cfgOf (i : ℕ) (s : (Fin n → Option Mark) × List (Fin n) × Bool × List (Fin n)) : Cfg n :=
  ⟨s.1, s.2.2.2, s.2.1, s.2.2.1, i⟩

/-- A `while` loop whose iterations are steps of the search runs until the stack is empty. -/
private theorem while_run (succ : Fin n → List (Fin n)) (i : ℕ)
    (f : Unit → (Fin n → Option Mark) × List (Fin n) × Bool × List (Fin n) →
      Id (ForInStep ((Fin n → Option Mark) × List (Fin n) × Bool × List (Fin n))))
    (hf : ∀ s, match (f () s).run with
      | .done s' => s' = s ∧ s.2.2.2 = []
      | .yield s' => step succ (cfgOf i s) = some (cfgOf i s'))
    (s : (Fin n → Option Mark) × List (Fin n) × Bool × List (Fin n)) :
    Runs succ (cfgOf i s) (cfgOf i ((forIn Lean.Loop.mk s f).run.1,
      (forIn Lean.Loop.mk s f).run.2.1, (forIn Lean.Loop.mk s f).run.2.2.1, [])) := by
  refine Util.whileInduction f (InvImage.wf (fun s => measure succ (cfgOf i s)) wellFounded_lt)
    (fun s' => Runs succ (cfgOf i s) (cfgOf i s'))
    (fun s' => Runs succ (cfgOf i s) (cfgOf i (s'.1, s'.2.1, s'.2.2.1, []))) ?_ s .refl
  intro s' hs'
  have h := hf s'
  revert h
  cases (f () s').run with
  | done t => rintro ⟨rfl, h⟩; rw [← h]; exact hs'
  | yield t => exact fun h => ⟨hs'.tail h, topoSortTerminates succ _ _ h⟩

/-- A `for` loop over the states whose iterations are runs of the search, each advancing the root
counter, is a run until the counter is `n`. -/
private theorem for_run (succ : Fin n → List (Fin n))
    (f : Fin n → (Fin n → Option Mark) × List (Fin n) × Bool →
      Id (ForInStep ((Fin n → Option Mark) × List (Fin n) × Bool)))
    (hf : ∀ x s, ∃ s', f x s = pure (.yield s') ∧
      Runs succ (cfgOf x (s.1, s.2.1, s.2.2, [])) (cfgOf (x + 1) (s'.1, s'.2.1, s'.2.2, [])))
    (l : List (Fin n)) (k : ℕ) (hk : k ≤ n) (hl : l = (List.finRange n).drop k)
    (s : (Fin n → Option Mark) × List (Fin n) × Bool) :
    Runs succ (cfgOf k (s.1, s.2.1, s.2.2, []))
      (cfgOf n ((forIn l s f).run.1, (forIn l s f).run.2.1, (forIn l s f).run.2.2, [])) := by
  induction l generalizing k s with
  | nil =>
    have : n ≤ k := by
      have := congrArg List.length hl
      simp only [List.length_nil, List.length_drop, List.length_finRange] at this
      omega
    obtain rfl := le_antisymm hk this
    exact .refl
  | cons x l ih =>
    have hkn : k < n := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by simpa using h)] at hl
      exact absurd hl (by simp)
    rw [List.drop_eq_getElem_cons (by simpa using hkn)] at hl
    obtain ⟨hx, hl⟩ := List.cons.inj hl
    obtain ⟨s', hs', hr⟩ := hf x s
    have hxk : x.val = k := by rw [hx]; simp
    rw [hxk] at hr
    rw [List.forIn_cons, hs']
    exact hr.trans (ih (k + 1) hkn hl s')

/-- The inner `for` loop is `pushSuccs`. -/
private theorem pushSuccs_eq (m : Fin n → Option Mark) (ts D : List (Fin n)) (a : Bool) :
    (forIn ts (a, D) fun w (s : Bool × List (Fin n)) =>
      match m w with
      | some Mark.temp => pure (ForInStep.yield (false, s.2))
      | none => pure (ForInStep.yield (s.1, w :: s.2))
      | some Mark.perm => pure (ForInStep.yield (s.1, s.2)) : Id _) =
      pure ((pushSuccs m ts D a).2, (pushSuccs m ts D a).1) := by
  induction ts generalizing D a with
  | nil => rfl
  | cons w ts ih =>
    rw [List.forIn_cons]
    rcases hw : m w with _ | _ | _ <;> simp only [pushSuccs, hw, pure_bind] <;> exact ih _ _

/-- **The loop is a run of `step`**: `topoSort` returns the order of the configuration in which the
search stops, or `none` if the flag of that configuration is cleared. -/
private theorem topoSort_run (succ : Fin n → List (Fin n)) :
    ∃ c, Runs succ (init n) c ∧ step succ c = none ∧
      topoSort succ = if c.acyc then some c.order else none := by
  unfold topoSort
  simp only [Id.run]
  refine ⟨_, for_run succ _ ?_ _ 0 (Nat.zero_le n) rfl (fun _ => none, [], true),
    step_end succ _ rfl (lt_irrefl n), rfl⟩
  rintro x ⟨marks, order, acyc⟩
  by_cases hx : marks x = none
  · simp only [hx, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have hroot : step succ (cfgOf x (marks, order, acyc, [])) =
        some (cfgOf (x + 1) (marks, order, acyc, [x])) :=
      step_root succ _ rfl x.2 hx
    refine .head hroot (while_run succ (x + 1) _ ?_ (marks, order, acyc, [x]))
    rintro ⟨m, o, a, D⟩
    rcases D with _ | ⟨y, D⟩
    · exact ⟨rfl, rfl⟩
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte, List.head_cons,
        List.tail_cons]
      rcases hy : m y with _ | _ | _
      · have h := pushSuccs_eq (Function.update m y (some Mark.temp)) (succ y) (y :: D) a
        simp only [step, cfgOf, hy, Id.run_bind, Id.run_pure, Option.some.injEq, Cfg.mk.injEq,
          true_and, and_true]
        exact ⟨congrArg Prod.snd h.symm, congrArg Prod.fst h.symm⟩
      · simp [step, cfgOf, hy]
      · simp [step, cfgOf, hy]
  · simp only [hx, ↓reduceIte]
    exact ⟨_, rfl, .single (step_root_marked succ _ rfl x.2 hx)⟩

/-! ## Correctness of `topoSort` -/

/-- The invariant of the search on any graph, as long as no cycle has been found. -/
private structure Sound (succ : Fin n → List (Fin n)) (c : Cfg n) : Prop where
  good : Good succ c
  /-- A successor of a state on the current path is finished, or above it on the stack. -/
  path : ∀ D₁ x D₂, c.depth = D₁ ++ x :: D₂ → c.marks x = some Mark.temp →
    ∀ w ∈ succ x, c.marks w = some Mark.perm ∨ w ∈ D₁
  temp : ∀ a, c.marks a = some Mark.temp → a ∈ c.depth
  todo : ∀ a : Fin n, a.val < c.idx → c.marks a = none → a ∈ c.depth

/-- `Sound` from its fields, for a configuration given by its variables. -/
private theorem Sound.of {succ : Fin n → List (Fin n)} {marks : Fin n → Option Mark}
    {depth order : List (Fin n)} {acyc : Bool} {idx : ℕ}
    (perm : ∀ a, marks a = some Mark.perm ↔ a ∈ order) (nodup : order.Nodup)
    (closed : ∀ l1 a l2, order = l1 ++ a :: l2 → ∀ b ∈ succ a, b ∈ l1)
    (path : ∀ D₁ x D₂, depth = D₁ ++ x :: D₂ → marks x = some Mark.temp →
      ∀ w ∈ succ x, marks w = some Mark.perm ∨ w ∈ D₁)
    (temp : ∀ a, marks a = some Mark.temp → a ∈ depth)
    (todo : ∀ a : Fin n, a.val < idx → marks a = none → a ∈ depth) :
    Sound succ ⟨marks, depth, order, acyc, idx⟩ :=
  ⟨⟨perm, nodup, closed⟩, path, temp, todo⟩

private theorem sound_init (succ : Fin n → List (Fin n)) : Sound succ (init n) where
  good := ⟨by simp [init], by simp [init], by simp [init]⟩
  path := by simp [init]
  temp := by simp [init]
  todo := by simp [init]

private theorem sound_step {succ : Fin n → List (Fin n)} {c c' : Cfg n}
    (I : c.acyc = true → Sound succ c) (h : step succ c = some c') :
    c'.acyc = true → Sound succ c' := by
  obtain ⟨marks, depth, order, acyc, idx⟩ := c
  rcases depth with _ | ⟨x, D⟩
  · by_cases hi : idx < n
    · by_cases hm : marks ⟨idx, hi⟩ = none
      · rw [step_root succ _ rfl hi hm] at h
        cases h
        intro ha
        obtain ⟨⟨hp, hn, hc⟩, -, ht, hd⟩ := I ha
        refine .of hp hn hc ?_ (fun a h => absurd (ht a h) (by simp)) fun a hlt hna => ?_
        · intro D₁ y D₂ e hy
          have hmem : y ∈ [(⟨idx, hi⟩ : Fin n)] := by
            have e : [(⟨idx, hi⟩ : Fin n)] = D₁ ++ y :: D₂ := e
            rw [e]; simp
          rw [List.mem_singleton.1 hmem] at hy
          exact absurd (hm.symm.trans hy) (by simp)
        · by_cases hlt' : a.val < idx
          · exact absurd (hd a hlt' hna) (by simp)
          · have hlt : a.val < idx + 1 := hlt
            exact List.mem_singleton.2 (Fin.ext (by simp; omega))
      · rw [step_root_marked succ _ rfl hi hm] at h
        cases h
        intro ha
        obtain ⟨⟨hp, hn, hc⟩, hpa, ht, hd⟩ := I ha
        refine .of hp hn hc hpa ht fun a hlt hna => ?_
        by_cases hlt' : a.val < idx
        · exact hd a hlt' hna
        · have hlt : a.val < idx + 1 := hlt
          have : a = ⟨idx, hi⟩ := Fin.ext (by simp; omega)
          exact absurd (this ▸ hna) hm
    · rw [step_end succ _ rfl hi] at h
      cases h
  · rcases hm : marks x with _ | _ | _
    · -- `x` is visited for the first time
      simp only [step, hm, Option.some.injEq] at h
      subst h
      obtain ⟨hs, hf⟩ := pushSuccs_spec (Function.update marks x (some Mark.temp)) (succ x) (x :: D) acyc
      intro ha
      obtain ⟨ha, hnt⟩ := hf.1 ha
      obtain ⟨⟨hp, hn, hc⟩, hpa, ht, hd⟩ := I ha
      dsimp only at hp hn hc hpa ht hd hs ⊢
      have hperm : ∀ a, marks a = some Mark.perm →
          Function.update marks x (some Mark.temp) a = some Mark.perm := by
        intro a h
        rw [Function.update_of_ne (by rintro rfl; simp [hm] at h)]; exact h
      -- the successors of `x` are finished or pushed
      have hx : ∀ w ∈ succ x, Function.update marks x (some Mark.temp) w = some Mark.perm ∨
          w ∈ ((succ x).filter fun w =>
            decide (Function.update marks x (some Mark.temp) w = none)).reverse := by
        intro w hw
        rcases hmw : Function.update marks x (some Mark.temp) w with _ | _ | _
        · exact .inr (by simp [hw, hmw])
        · exact absurd hmw (hnt w hw)
        · exact .inl rfl
      refine .of (fun a => ?_) hn hc ?_ (fun a h => ?_) fun a hlt h => ?_
      · by_cases hax : a = x
        · subst hax
          simp [← hp, hm]
        · simp [Function.update_of_ne hax, hp]
      · intro D₁ y D₂ e hy w hw
        rw [hs] at e
        rcases List.append_eq_append_iff.1 e with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
        · -- `y` is `x` or below it
          rcases as with _ | ⟨z, as⟩
          · obtain ⟨rfl, -⟩ := List.cons.inj h2
            rw [h1, List.append_nil]
            exact hx w hw
          · obtain ⟨rfl, hD⟩ := List.cons.inj h2
            by_cases hyx : y = x
            · subst hyx
              exact (hx w hw).imp_right fun h => by rw [h1]; exact List.mem_append_left _ h
            · rw [Function.update_of_ne hyx] at hy
              rcases hpa (x :: as) y D₂ (by rw [hD]; rfl) hy w hw with h | h
              · exact .inl (hperm w h)
              · exact .inr (by rw [h1]; exact List.mem_append_right _ h)
        · -- a pushed state is not marked
          rcases bs with _ | ⟨z, bs⟩
          · obtain ⟨rfl, -⟩ := List.cons.inj h2
            rw [List.append_nil] at h1
            rw [← h1]
            exact hx w hw
          · obtain ⟨rfl, -⟩ := List.cons.inj h2
            have : y ∈ ((succ x).filter fun w =>
                decide (Function.update marks x (some Mark.temp) w = none)).reverse := by
              rw [h1]; simp
            simp only [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at this
            rw [this.2] at hy
            cases hy
      · rw [hs]
        refine List.mem_append_right _ ?_
        by_cases hax : a = x
        · simp [hax]
        · rw [Function.update_of_ne hax] at h
          exact ht a h
      · rw [hs]
        refine List.mem_append_right _ ?_
        by_cases hax : a = x
        · simp [hax]
        · rw [Function.update_of_ne hax] at h
          exact hd a hlt h
    · -- all successors of `x` are finished
      simp only [step, hm, Option.some.injEq] at h
      subst h
      intro ha
      obtain ⟨⟨hp, hn, hc⟩, hpa, ht, hd⟩ := I ha
      dsimp only at hp hn hc hpa ht hd ⊢
      have hxo : x ∉ order := by rw [← hp, hm]; simp
      have hsucc : ∀ w ∈ succ x, w ∈ order := fun w hw =>
        (hp w).1 ((hpa [] x D rfl hm w hw).resolve_right (by simp))
      refine .of (fun a => ?_) ?_ (closed_snoc succ order x hc hsucc) ?_ (fun a h => ?_)
        fun a hlt h => ?_
      · by_cases hax : a = x
        · simp [hax]
        · simp [hp, hax]
      · exact List.nodup_append.2 ⟨hn, by simp, by
          intro a hao b hb; rw [List.mem_singleton.1 hb]; rintro rfl; exact hxo hao⟩
      · intro D₁ y D₂ e hy w hw
        have hyx : y ≠ x := by rintro rfl; simp at hy
        rw [Function.update_of_ne hyx] at hy
        by_cases hwx : w = x
        · exact .inl (by simp [hwx])
        · rw [Function.update_of_ne hwx]
          rcases hpa (x :: D₁) y D₂ (by rw [e]; rfl) hy w hw with h | h
          · exact .inl h
          · exact .inr ((List.mem_cons.1 h).resolve_left hwx)
      · have hax : a ≠ x := by rintro rfl; simp at h
        rw [Function.update_of_ne hax] at h
        exact (List.mem_cons.1 (ht a h)).resolve_left hax
      · have hax : a ≠ x := by rintro rfl; simp at h
        rw [Function.update_of_ne hax] at h
        exact (List.mem_cons.1 (hd a hlt h)).resolve_left hax
    · -- `x` was finished through another entry of the stack
      simp only [step, hm, Option.some.injEq] at h
      subst h
      intro ha
      obtain ⟨⟨hp, hn, hc⟩, hpa, ht, hd⟩ := I ha
      dsimp only at hp hn hc hpa ht hd ⊢
      refine .of hp hn hc ?_ (fun a h => ?_) fun a hlt h => ?_
      · intro D₁ y D₂ e hy w hw
        rcases hpa (x :: D₁) y D₂ (by rw [e]; rfl) hy w hw with h | h
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl hm
          · exact .inr h
      · exact (List.mem_cons.1 (ht a h)).resolve_left (by rintro rfl; simp [hm] at h)
      · exact (List.mem_cons.1 (hd a hlt h)).resolve_left (by rintro rfl; simp [hm] at h)

/-- The search only stops with an empty stack, when all states have been tried as root. -/
private theorem step_eq_none {succ : Fin n → List (Fin n)} {c : Cfg n} (h : step succ c = none) :
    c.depth = [] ∧ n ≤ c.idx := by
  obtain ⟨marks, depth, order, acyc, idx⟩ := c
  rcases depth with _ | ⟨x, D⟩
  · refine ⟨rfl, not_lt.1 fun hi => ?_⟩
    by_cases hm : marks ⟨idx, hi⟩ = none
    · rw [step_root succ _ rfl hi hm] at h; cases h
    · rw [step_root_marked succ _ rfl hi hm] at h; cases h
  · rcases hm : marks x with _ | _ | _ <;> simp [step, hm] at h

/-- Headline: correctness of the loop `topoSort`. -/
theorem topoSortRunCorrect {n : ℕ} (succ : Fin n → List (Fin n)) : TopoSortRunCorrect succ := by
  obtain ⟨c, hr, hstop, e⟩ := topoSort_run succ
  have hI : c.acyc = true → Sound succ c := by
    clear hstop e
    induction hr with
    | refl => exact fun _ => sound_init succ
    | tail _ h ih => exact sound_step ih h
  unfold TopoSortRunCorrect
  rw [e]
  by_cases ha : c.acyc = true
  · rw [ite_eq_left ha]
    obtain ⟨⟨hp, hn, hc⟩, -, ht, hd⟩ := hI ha
    obtain ⟨hD, hidx⟩ := step_eq_none hstop
    rw [hD] at ht hd
    refine ⟨hn, fun v => (hp v).1 ?_, hc⟩
    rcases hm : c.marks v with _ | _ | _
    · exact absurd (hd v (v.2.trans_le hidx) hm) (by simp)
    · exact absurd (ht v hm) (by simp)
    · rfl
  · rw [ite_eq_right ha]
    exact fun hA => ha (topoSortCorrect succ hA c hr hstop).1

end MercLib.Sigref.Topo
