module

public import MercVerified.Sabre.Proofs.Partition_Proofs
import all MercVerified.Sabre.Proofs.Basic_Proofs
import all MercVerified.Sabre.Proofs.IterMut_Proofs
import all Aeneas.Std.Alloc.Vec
import all Aeneas.Std.Slice
import all Aeneas.Std.SliceIter
import all MercVerified.Code.Funs

@[expose] public section

noncomputable section

/-!
# The destinations of `derive_transition`, on merc's side

`build_set_automaton_destinations` turns every part of `partition` into a destination: the gcp
of its positions and its goals shortened by it (`parts_loop_ok`); then
`add_fresh_match_goals` adds the fresh goals at the argument positions to the part that has an
obligation there, and the initial state at the other argument positions (`add_fresh_ok`).

Machine-generated; may be freely edited or regenerated (see AGENTS.md).
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open MercLib.SetAutomaton
open verified
open MercVerified.Sabre

namespace MercVerified.Sabre.Proofs

section Generic

variable {F : Type} [DecidableEq F]

/-- Shorten every position of the goals `K` by the prefix `c`. -/
def shortenState (c : Position) (K : State F) : State F :=
  K.image fun g => ⟨g.obligations.image fun a => ⟨a.pat, shorten c a.pos⟩, ⟨g.announcement.pat, shorten c g.announcement.pos⟩⟩

/-- The fresh goals at the position `q`. -/
def freshI (Ls : Finset (Pat F)) (q : Position) : State F :=
  Ls.image fun p => ⟨{⟨p, q⟩}, ⟨p, q⟩⟩

end Generic

/-! ### The order on match goals -/

/-- merc's derived `Ord` on match goals is a total preorder, given that its orders on terms and
rules are. -/
theorem matchGoal_total : core.cmp.Ord.IsTotalOrder
    merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCmpOrd := by
  obtain ⟨ce, hce, hcet⟩ := expr_cmp
  obtain ⟨cr, hcr, hcrt⟩ := rule_cmp
  have te := transCmp_of_isTotalPreorder ce hcet
  have tr := transCmp_of_isTotalPreorder cr hcrt
  let cO : MatchObligation → MatchObligation → Ordering :=
    compareLex (fun a b => ce a.pattern b.pattern)
      (fun a b => compare (toPos a.position) (toPos b.position))
  let cA : MatchAnnouncement → MatchAnnouncement → Ordering :=
    compareLex (fun a b => cr a.rule b.rule)
      (compareLex (fun a b => compare (toPos a.position) (toPos b.position))
        (fun a b => compare a.symbols_seen.val b.symbols_seen.val))
  let cG : MatchGoal → MatchGoal → Ordering :=
    compareLex (fun g h => List.compareLex cO g.obligations.val h.obligations.val)
      (fun g h => cA g.announcement h.announcement)
  have tO : Std.TransCmp cO := @Std.instTransCmpCompareLex _ _ _
    (transCmp_comap ce fun a : MatchObligation => a.pattern)
    (transCmp_comap compare fun a : MatchObligation => toPos a.position)
  have tA : Std.TransCmp cA := @Std.instTransCmpCompareLex _ _ _
    (transCmp_comap cr fun a : MatchAnnouncement => a.rule)
    (@Std.instTransCmpCompareLex _ _ _
      (transCmp_comap compare fun a : MatchAnnouncement => toPos a.position)
      (transCmp_comap compare fun a : MatchAnnouncement => a.symbols_seen.val))
  have tG : Std.TransCmp cG := @Std.instTransCmpCompareLex _ _ _
    (transCmp_comap (List.compareLex cO) fun g : MatchGoal => g.obligations.val)
    (transCmp_comap cA fun g : MatchGoal => g.announcement)
  have hO : ∀ a b, merc_sabre.set_automaton.automaton.MatchObligation.Insts.CoreCmpOrd.cmp a b =
      ok (cO a b) := by
    intro a b
    simp only [merc_sabre.set_automaton.automaton.MatchObligation.Insts.CoreCmpOrd.cmp, hce,
      Std.bind_ok, pos_cmp_ok, cO, compareLex]
    cases ce a.pattern b.pattern <;> rfl
  have hA : ∀ a b, merc_sabre.set_automaton.automaton.MatchAnnouncement.Insts.CoreCmpOrd.cmp a b =
      ok (cA a b) := by
    intro a b
    simp only [merc_sabre.set_automaton.automaton.MatchAnnouncement.Insts.CoreCmpOrd.cmp, hcr,
      Std.bind_ok, pos_cmp_ok, cA, compareLex]
    cases cr a.rule b.rule <;> cases compare (toPos a.position) (toPos b.position) <;> rfl
  have hG : ∀ g h, merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCmpOrd.cmp g h =
      ok (cG g h) := by
    intro g h
    simp only [merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCmpOrd.cmp,
      alloc.vec.Vec.cmp_spec _
        merc_sabre.set_automaton.automaton.MatchObligation.Insts.CoreCmpOrd cO hO, Std.bind_ok, hA, cG, compareLex]
    cases List.compareLex cO g.obligations.val h.obligations.val <;> rfl
  exact @isTotalOrder_of _ _ cG tG hG

/-- The `lt` of the order on match goals agrees with its `cmp`: merc's `partial_cmp` is
`Some(self.cmp(other))`. -/
theorem matchGoal_ltAgrees : core.cmp.Ord.LtAgrees
    merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCmpOrd :=
  core.cmp.Ord.ltAgrees_of_partialAgrees _ rfl fun a b o h => by
    have h' : merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCmpOrd.cmp a b = ok o := h
    show merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCmpPartialOrdMatchGoal.partial_cmp
      a b = _
    rw [merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCmpPartialOrdMatchGoal.partial_cmp,
      h', Std.bind_ok]

/-! ### The obligation positions of a part -/

/-- One obligation step of the loop that collects the obligation positions. -/
def oblStep (mo : MatchObligation) (acc : alloc.vec.Vec DataPosition) :
    Result (alloc.vec.Vec DataPosition) := do
  let dp ← merc_sabre.utilities.data_position.DataPosition.Insts.CoreCloneClone.clone mo.position
  alloc.vec.Vec.push acc dp

/-- One goal step of the loop that collects the obligation positions. -/
def goalStep (g : MatchGoal) (acc : alloc.vec.Vec DataPosition) :
    Result (alloc.vec.Vec DataPosition) := do
  let iter2 ← core.slice.Slice.iter (alloc.vec.Vec.deref g.obligations)
  merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0_loop0
    iter2 acc

theorem opp_inner_body_eq :
    ∀ it acc,
      merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0_loop0.body
        it acc = FoldBody oblStep it acc := by
  intro it acc
  unfold merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0_loop0.body
    FoldBody oblStep
  fcongr 1
  funext ⟨o, _⟩
  cases o <;> simp only [Std.bind_assoc] <;> rfl

theorem opp_outer_body_eq :
    ∀ it acc,
      merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0.body
        it acc = FoldBody goalStep it acc := by
  intro it acc
  unfold merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0.body
    FoldBody goalStep
  fcongr 1
  funext ⟨o, _⟩
  cases o <;> simp only [Std.bind_assoc] <;> rfl

/-- The obligation positions of a list of goals. -/
def oblPos (gs : List MatchGoal) : List Position :=
  gs.flatMap fun g => g.obligations.val.map (toPos ·.position)

theorem goalStep_spec (g : MatchGoal) (acc : alloc.vec.Vec DataPosition)
    (hlen : acc.val.length + g.obligations.val.length ≤ Std.Usize.max) :
    goalStep g acc ⦃ acc' => acc'.val.map toPos = acc.val.map toPos ++
      g.obligations.val.map (toPos ·.position) ∧
      acc'.val.length = acc.val.length + g.obligations.val.length ⦄ := by
  unfold goalStep
  simp only [core.slice.Slice.iter, Std.bind_ok]
  unfold merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0_loop0
  have hfun : (fun (x : core.slice.iter.Iter MatchObligation × alloc.vec.Vec DataPosition) =>
      match x with
      | (iter1, acc1) =>
        merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0_loop0.body
          iter1 acc1) = fun p => FoldBody oblStep p.1 p.2 := by
    funext ⟨a, b⟩; exact opp_inner_body_eq a b
  rw [hfun]
  have hd : alloc.vec.Vec.deref g.obligations = g.obligations.slice := by
    unfold alloc.vec.Vec.deref; exact Slice.val_from g.obligations.slice _
  rw [hd]
  have := fold_loop_spec oblStep
    (fun (l : List MatchObligation) (a : alloc.vec.Vec DataPosition) =>
      a.val.map toPos = acc.val.map toPos ++ l.map (toPos ·.position) ∧
      a.val.length = acc.val.length + l.length)
    ⟨g.obligations.slice, 0⟩ rfl acc (by simp) ?_
  · exact this
  intro j hj u hu
  have hj' : j < g.obligations.val.length := hj
  change u.val.map toPos = acc.val.map toPos ++ (g.obligations.val.take j).map (toPos ·.position) ∧
    u.val.length = acc.val.length + (g.obligations.val.take j).length at hu
  show oblStep (g.obligations.val[j]) u ⦃ u' => u'.val.map toPos = acc.val.map toPos ++
    (g.obligations.val.take (j + 1)).map (toPos ·.position) ∧
    u'.val.length = acc.val.length + (g.obligations.val.take (j + 1)).length ⦄
  obtain ⟨dp, hdp, hdpv⟩ := pos_clone_ok (g.obligations.val[j]).position
  have hul : u.val.length < Std.Usize.max := by
    have := hu.2
    simp only [List.length_take] at this
    omega
  obtain ⟨u', hu', hu'v⟩ := push_ok u dp hul
  unfold oblStep
  simp only [hdp, Std.bind_ok, hu', WP.spec_ok]
  rw [hu'v]
  refine ⟨?_, ?_⟩
  · rw [List.map_append, hu.1, List.take_succ_eq_append_getElem hj']
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, toPos_eq, hdpv]
  · rw [List.length_append, hu.2]
    simp only [List.length_take, List.length_singleton]
    omega

/-- The loop over the goals of a part collects their obligation positions. -/
theorem opp_loop_ok (p : alloc.vec.Vec MatchGoal)
    (hsz : (p.val.map fun g => g.obligations.val.length).sum ≤ Std.Usize.max) :
    ∃ op, merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0
        { slice := alloc.vec.Vec.deref p, i := 0 } (alloc.vec.Vec.new DataPosition) = ok op ∧
      op.val.map toPos = oblPos p.val := by
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0
  have hfun : (fun (x : core.slice.iter.Iter MatchGoal × alloc.vec.Vec DataPosition) =>
      match x with
      | (iter1, acc1) =>
        merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0.body
          iter1 acc1) = fun p => FoldBody goalStep p.1 p.2 := by
    funext ⟨a, b⟩; exact opp_outer_body_eq a b
  rw [hfun]
  have hd : (alloc.vec.Vec.deref p).val = p.val := by simp [alloc.vec.Vec.deref]
  have := fold_loop_spec goalStep
    (fun (l : List MatchGoal) (a : alloc.vec.Vec DataPosition) =>
      a.val.map toPos = oblPos l ∧ a.val.length = (l.map fun g => g.obligations.val.length).sum)
    ⟨alloc.vec.Vec.deref p, 0⟩ rfl (alloc.vec.Vec.new DataPosition)
    (by simp [alloc.vec.Vec.new, oblPos]) ?_
  · apply WP.spec_mono this
    intro op hop
    rw [hd] at hop
    exact hop.1
  intro j hj u hu
  simp only [hd] at hj hu ⊢
  have hj' : j < p.val.length := hj
  have hsum : u.val.length + (p.val[j]).obligations.val.length ≤ Std.Usize.max := by
    rw [hu.2]
    have e := congrArg (fun l : List MatchGoal => (l.map fun g => g.obligations.val.length).sum)
      (List.take_append_drop (j + 1) p.val)
    simp only [List.map_append, List.sum_append] at e
    rw [List.take_succ_eq_append_getElem hj'] at e
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at e
    omega
  apply WP.spec_mono (goalStep_spec p.val[j] u hsum)
  intro u' ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [h1, hu.1, List.take_succ_eq_append_getElem hj']
    simp only [oblPos, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · rw [h2, hu.2, List.take_succ_eq_append_getElem hj']
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]

/-! ### One part -/

/-- Shorten the positions of a goal by the prefix `c`. -/
def shortG (c : Position) (g : Goal F) : Goal F :=
  ⟨g.obligations.image fun a => ⟨a.pat, shorten c a.pos⟩, ⟨g.announcement.pat, shorten c g.announcement.pos⟩⟩

theorem toFinset_map' {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext x; simp

theorem absObl_eq : absObl = fun mo => ⟨toPat mo.pattern, toPos mo.position⟩ := rfl

theorem shortenState_eq (c : Position) (K : State F) : shortenState c K = K.image (shortG c) := rfl

/-- `remove_prefix` read on the theory: the goals shortened by the prefix. -/
theorem absGoals_remove (c : Position) (P goals' : List MatchGoal)
    (h : goals'.map (fun g => (g.announcement.rule, g.announcement.symbols_seen,
          toPos g.announcement.position, g.obligations.val.map fun mo => (mo.pattern, toPos mo.position))) =
        P.map (fun g => (g.announcement.rule, g.announcement.symbols_seen,
          (toPos g.announcement.position).drop c.length,
          g.obligations.val.map fun mo => (mo.pattern, (toPos mo.position).drop c.length)))) :
    absGoals goals' = shortenState c (absGoals P) := by
  let Ψ : merc_sabre.rewrite_specification.Rule × Std.Usize × Position ×
      List (DataExpression × Position) → Goal F := fun q =>
    ⟨(q.2.2.2.map fun x => ⟨toPat x.1, x.2⟩).toFinset, ⟨toPat q.1.lhs, q.2.2.1⟩⟩
  have e : goals'.map (absGoal) = (P.map (absGoal)).map (shortG c) := by
    calc goals'.map (absGoal)
        = (goals'.map fun g => (g.announcement.rule, g.announcement.symbols_seen,
            toPos g.announcement.position,
            g.obligations.val.map fun mo => (mo.pattern, toPos mo.position))).map Ψ := by
          rw [List.map_map]
          apply List.map_congr_left
          intro g _
          simp [Ψ, absGoal, absObl_eq, absAnn, List.map_map, Function.comp_def]
      _ = (P.map (absGoal)).map (shortG c) := by
          rw [h, List.map_map, List.map_map]
          apply List.map_congr_left
          intro g _
          simp [Ψ, shortG, absGoal, absObl_eq, absAnn, shorten, List.map_map, Function.comp_def,
            ← toFinset_map']
  rw [shortenState_eq, absGoals, e, toFinset_map', absGoals]

theorem goalPositions_mem_ann {gs : List MatchGoal} {g : MatchGoal} (h : g ∈ gs) :
    toPos g.announcement.position ∈ goalPositions gs := by
  simp only [goalPositions, List.mem_toFinset, List.mem_flatMap]
  exact ⟨g, h, List.mem_cons_self⟩

/-- The steps of the loop body of `build_set_automaton_destinations` for one part. -/
theorem part_ok (P : alloc.vec.Vec MatchGoal) (hne : P.val ≠ []) (hb : ∀ g ∈ P.val, GoalBounded g)
    (hsz : (P.val.map fun g => g.obligations.val.length).sum ≤ Std.Usize.max) :
    ∃ op gcp len goals s3,
      merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0_loop0
        { slice := alloc.vec.Vec.deref P, i := 0 } (alloc.vec.Vec.new DataPosition) = ok op ∧
      merc_sabre.set_automaton.match_goal.MatchGoal.greatest_common_prefix
        (alloc.vec.Vec.deref P) = ok gcp ∧
      merc_sabre.utilities.data_position.DataPosition.len gcp = ok len ∧
      merc_sabre.set_automaton.match_goal.MatchGoal.remove_prefix P len = ok goals ∧
      core.slice.Slice.sort_unstable merc_sabre.set_automaton.match_goal.MatchGoal.Insts.CoreCmpOrd
        goals.slice = ok s3 ∧
      toPos gcp = Position.gcp (goalPositions P.val) ∧ len.val = (toPos gcp).length ∧
      absGoals s3.val = shortenState (toPos gcp) (absGoals P.val) ∧
      s3.val.length = P.val.length ∧ op.val.map toPos = oblPos P.val ∧
      (∀ g ∈ s3.val, ∃ g0 ∈ P.val, g.announcement.rule = g0.announcement.rule ∧
        toPos gcp ++ toPos g.announcement.position = toPos g0.announcement.position ∧
        g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
          g0.obligations.val.map (fun mo => (mo.pattern, (toPos mo.position).drop (toPos gcp).length))) ∧
      ∀ g0 ∈ P.val, ∃ g ∈ s3.val, g.announcement.rule = g0.announcement.rule ∧
        toPos gcp ++ toPos g.announcement.position = toPos g0.announcement.position ∧
        g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
          g0.obligations.val.map (fun mo => (mo.pattern, (toPos mo.position).drop (toPos gcp).length)) := by
  have hd : (alloc.vec.Vec.deref P).val = P.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨op, hop, hopv⟩ := opp_loop_ok P hsz
  obtain ⟨gcp, hgcp, hgcpv⟩ := greatest_common_prefix_spec (alloc.vec.Vec.deref P)
    (by rw [hd]; exact hne) (by rw [hd]; exact hb)
  rw [hd] at hgcpv
  obtain ⟨g0, hg0⟩ := List.exists_mem_of_ne_nil _ hne
  have hq0 := goalPositions_mem_ann hg0
  have hpre : ∀ q ∈ goalPositions P.val, toPos gcp <+: q := by
    rw [hgcpv]; exact (gcp_spec hq0).1
  have hbg : Bounded gcp := by
    rw [bounded_iff]
    have := (hpre _ hq0).length_le
    have := (bounded_iff _).1 (hb g0 hg0).1
    omega
  obtain ⟨len, hlen, hlenv⟩ := len_ok gcp hbg
  rw [← length_toPos] at hlenv
  obtain ⟨goals, hgoals, hgv⟩ := remove_prefix_spec P len hb (fun q hq => by
    rw [hlenv]; exact (hpre q hq).length_le)
  obtain ⟨s3, hs3, hperm, -⟩ := core.slice.Slice.sort_unstable_spec _ (matchGoal_total) matchGoal_ltAgrees
    goals.slice
  refine ⟨op, gcp, len, goals, s3, hop, hgcp, hlen, hgoals, hs3, hgcpv, hlenv, ?_, ?_, hopv, ?_, ?_⟩
  · rw [hlenv] at hgv
    rw [← absGoals_remove (toPos gcp) P.val goals.val hgv]
    unfold absGoals
    exact List.toFinset_eq_of_perm _ _ (hperm.map _)
  · rw [hperm.length_eq]
    have := congrArg List.length hgv
    simp only [List.length_map] at this
    exact this
  · intro g hg
    have hg' : g ∈ goals.val := hperm.subset hg
    have hm := List.mem_map_of_mem (f := fun g : MatchGoal => (g.announcement.rule,
      g.announcement.symbols_seen, toPos g.announcement.position,
      g.obligations.val.map fun mo => (mo.pattern, toPos mo.position))) hg'
    rw [hgv] at hm
    obtain ⟨g0, hg0, he⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at he
    refine ⟨g0, hg0, he.1.symm, ?_, ?_⟩
    · rw [← he.2.2.1, hlenv]
      exact List.prefix_iff_eq_append.1 (hpre _ (goalPositions_mem_ann hg0))
    · rw [← he.2.2.2, hlenv]
  · intro g0 hg0
    have hm := List.mem_map_of_mem (f := fun g : MatchGoal => (g.announcement.rule,
      g.announcement.symbols_seen, (toPos g.announcement.position).drop len.val,
      g.obligations.val.map fun mo => (mo.pattern, (toPos mo.position).drop len.val))) hg0
    rw [← hgv] at hm
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at he
    refine ⟨g, hperm.symm.subset hg, he.1, ?_, ?_⟩
    · rw [he.2.2.1, hlenv]
      exact List.prefix_iff_eq_append.1 (hpre _ (goalPositions_mem_ann hg0))
    · rw [he.2.2.2, hlenv]

/-- What the loop of `build_set_automaton_destinations` makes of one part `P`: the destination
`e` at the gcp of its positions with its goals shortened by it, the obligation positions `op` and
the length `len` of the gcp. -/
def PartOut (P : alloc.vec.Vec MatchGoal) (e : DataPosition × GoalsOrInitial)
    (op : alloc.vec.Vec DataPosition) (len : Std.Usize) : Prop :=
  ∃ gs : alloc.vec.Vec MatchGoal, e.2 = .Goals gs ∧
    toPos e.1 = Position.gcp (goalPositions P.val) ∧ len.val = (toPos e.1).length ∧
    absGoals gs.val = shortenState (toPos e.1) (absGoals P.val) ∧
    gs.val.length = P.val.length ∧ op.val.map toPos = oblPos P.val ∧
    (∀ g ∈ gs.val, ∃ g0 ∈ P.val, g.announcement.rule = g0.announcement.rule ∧
      toPos e.1 ++ toPos g.announcement.position = toPos g0.announcement.position ∧
      g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
        g0.obligations.val.map (fun mo => (mo.pattern, (toPos mo.position).drop (toPos e.1).length))) ∧
    ∀ g0 ∈ P.val, ∃ g ∈ gs.val, g.announcement.rule = g0.announcement.rule ∧
      toPos e.1 ++ toPos g.announcement.position = toPos g0.announcement.position ∧
      g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
        g0.obligations.val.map (fun mo => (mo.pattern, (toPos mo.position).drop (toPos e.1).length))

theorem intoIter_next_cons {T : Type} (it : alloc.vec.into_iter.IntoIter T) (x : T) (t : List T)
    (h : it.val = x :: t) :
    ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, it') ∧ it'.val = t := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · next h' => rw [h] at h'; cases h'
  · next hd tl h' =>
    rw [h] at h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h'
    exact ⟨_, rfl, by simp⟩

theorem intoIter_next_nil {T : Type} (it : alloc.vec.into_iter.IntoIter T) (h : it.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · next hd tl h' => rw [h] at h'; cases h'

/-- **The loop over the parts** of `build_set_automaton_destinations`. -/
theorem parts_loop_ok (parts : alloc.vec.Vec (alloc.vec.Vec MatchGoal))
    (hne : ∀ P ∈ parts.val, P.val ≠ []) (hb : ∀ P ∈ parts.val, ∀ g ∈ P.val, GoalBounded g)
    (hsz : ∀ P ∈ parts.val, (P.val.map fun g => g.obligations.val.length).sum ≤ Std.Usize.max) :
    ∃ dests opp gl,
      merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0 parts
        (alloc.vec.Vec.new (DataPosition × GoalsOrInitial))
        (alloc.vec.Vec.new (alloc.vec.Vec DataPosition)) (alloc.vec.Vec.new Std.Usize) =
        ok (dests, opp, gl) ∧
      dests.val.length = parts.val.length ∧ opp.val.length = parts.val.length ∧
      gl.val.length = parts.val.length ∧
      ∀ k (hk : k < parts.val.length), ∃ e op len, dests.val[k]? = some e ∧ opp.val[k]? = some op ∧
        gl.val[k]? = some len ∧ PartOut parts.val[k] e op len := by
  obtain ⟨⟨dests, opp, gl⟩, h, h1, h2, h3, h4⟩ := exists_ok_of_spec (m :=
    merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0 parts
        (alloc.vec.Vec.new (DataPosition × GoalsOrInitial))
        (alloc.vec.Vec.new (alloc.vec.Vec DataPosition)) (alloc.vec.Vec.new Std.Usize))
    (p := fun r => r.1.val.length = parts.val.length ∧ r.2.1.val.length = parts.val.length ∧
      r.2.2.val.length = parts.val.length ∧
      ∀ k (hk : k < parts.val.length), ∃ e op len, r.1.val[k]? = some e ∧ r.2.1.val[k]? = some op ∧
        r.2.2.val[k]? = some len ∧ PartOut parts.val[k] e op len) (by
    unfold merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0
    apply loop.spec_decr_nat
      (fun (p : alloc.vec.into_iter.IntoIter (alloc.vec.Vec MatchGoal) ×
          alloc.vec.Vec (DataPosition × GoalsOrInitial) × alloc.vec.Vec (alloc.vec.Vec DataPosition) ×
          alloc.vec.Vec Std.Usize) => p.1.val.length)
      (fun p => p.2.1.val.length ≤ parts.val.length ∧ p.1.val = parts.val.drop p.2.1.val.length ∧
        p.2.2.1.val.length = p.2.1.val.length ∧ p.2.2.2.val.length = p.2.1.val.length ∧
        ∀ k (hk : k < p.2.1.val.length) (hk' : k < parts.val.length), ∃ e op len,
          p.2.1.val[k]? = some e ∧ p.2.2.1.val[k]? = some op ∧ p.2.2.2.val[k]? = some len ∧
          PartOut parts.val[k] e op len)
    · rintro ⟨it, ds, os, ls⟩ ⟨hle, hit, hos, hls, hall⟩
      dsimp only at hle hit hos hls hall
      unfold merc_sabre.set_automaton.automaton.State.build_set_automaton_destinations_loop0.body
      have hmax := parts.property
      by_cases hlt : ds.val.length < parts.val.length
      · have hdrop : parts.val.drop ds.val.length =
            parts.val[ds.val.length] :: parts.val.drop (ds.val.length + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hdrop] at hit
        obtain ⟨it', hnext, hit'⟩ := intoIter_next_cons it _ _ hit
        set P := parts.val[ds.val.length] with hP
        have hPm : P ∈ parts.val := List.getElem_mem hlt
        obtain ⟨op, gcp, len, goals, s3, hop, hgcp, hlen, hgoals, hs3, hgcpv, hlenv, habs, hs3l,
          hopv, htr, hcmp⟩ := part_ok P (hne P hPm) (hb P hPm) (hsz P hPm)
        obtain ⟨os', hos', hos'v⟩ := push_ok os op (by omega)
        obtain ⟨ls', hls', hls'v⟩ := push_ok ls len (by omega)
        obtain ⟨ds', hds', hds'v⟩ := push_ok ds (gcp, .Goals ⟨s3⟩) (by omega)
        simp only [hnext, Std.bind_ok, core.slice.Slice.iter, hop, hos', hgcp, hlen, hls', hgoals,
          Std.uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut, hs3, hds', WP.spec_ok]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hds'v, List.length_append, List.length_singleton]; omega
        · rw [hit', hds'v, List.length_append, List.length_singleton]
        · simp [hos'v, hds'v, hos]
        · simp [hls'v, hds'v, hls]
        · intro k hk hk'
          rw [hds'v, List.length_append, List.length_singleton] at hk
          rw [hds'v, hos'v, hls'v]
          by_cases hkl : k < ds.val.length
          · obtain ⟨e, o, l', he, ho, hl, hpo⟩ := hall k hkl hk'
            refine ⟨e, o, l', ?_, ?_, ?_, hpo⟩
            · rw [List.getElem?_append_left hkl]; exact he
            · rw [List.getElem?_append_left (hos ▸ hkl)]; exact ho
            · rw [List.getElem?_append_left (hls ▸ hkl)]; exact hl
          · have hk2 : k = ds.val.length := by omega
            subst hk2
            refine ⟨(gcp, .Goals ⟨s3⟩), op, len, ?_, ?_, ?_, ⟨s3⟩, rfl, hgcpv, hlenv, habs, hs3l, hopv, htr, hcmp⟩
            · simp
            · rw [← hos]; simp
            · rw [← hls]; simp
        · show it'.val.length < it.val.length
          rw [hit', hit]
          simp
      · have hnil : it.val = [] := by
          rw [hit]; exact List.drop_eq_nil_of_le (by omega)
        simp only [intoIter_next_nil it hnil, Std.bind_ok, Std.uncurry_apply_pair, WP.spec_ok]
        have hk : ds.val.length = parts.val.length := by omega
        refine ⟨hk, by rw [hos, hk], by rw [hls, hk], fun k hk' => hall k (by omega) hk'⟩
    · refine ⟨by simp [alloc.vec.Vec.new], ?_, by simp [alloc.vec.Vec.new],
        by simp [alloc.vec.Vec.new], fun k hk => ?_⟩
      · simp [alloc.vec.Vec.new]
      · simp [alloc.vec.Vec.new] at hk)
  exact ⟨dests, opp, gl, h, h1, h2, h3, h4⟩

/-! ### `add_fresh_match_goals` -/

/-- The obligation positions of part `k`. -/
def oppPos (opp : List (alloc.vec.Vec DataPosition)) (k : ℕ) : List Position :=
  match opp[k]? with
  | some v => v.val.map toPos
  | none => []

theorem oppPos_of_lt (opp : List (alloc.vec.Vec DataPosition)) (k : ℕ) (h : k < opp.length) :
    oppPos opp k = opp[k].val.map toPos := by
  simp [oppPos, List.getElem?_eq_getElem h]

theorem vec_index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, b⟩, hr, hx, hb⟩ := exists_ok_of_spec (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [hr, hx, hb]

/-- The inner search loop: whether part `k` has an obligation comparable to `pos`. -/
theorem search_inner_ok (opp : Slice (alloc.vec.Vec DataPosition)) (pos : DataPosition)
    (k : Std.Usize) (hk : k.val < opp.val.length) (hpos : Bounded pos)
    (hb : ∀ q ∈ (opp.val[k.val]).val, Bounded q) :
    ∃ r, merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0_loop0_loop0 opp pos
        none k 0#usize = ok r ∧
      ((r = some k ∧ ∃ q ∈ oppPos opp.val k.val, Comparable (toPos pos) q) ∨
        (r = none ∧ ∀ q ∈ oppPos opp.val k.val, ¬ Comparable (toPos pos) q)) := by
  rw [oppPos_of_lt _ _ hk]
  set v := opp.val[k.val] with hv
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0_loop0_loop0
  apply loop.spec_decr_nat (fun (p : Option Std.Usize × Std.Usize) => v.val.length - p.2.val)
    (fun p => p.2.val ≤ v.val.length ∧
      ((p.1 = some k ∧ ∃ q ∈ (v.val.take p.2.val).map toPos, Comparable (toPos pos) q) ∨
        (p.1 = none ∧ ∀ q ∈ (v.val.take p.2.val).map toPos, ¬ Comparable (toPos pos) q)))
  · rintro ⟨key, j⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv
    unfold merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0_loop0_loop0.body
    have hmax := v.property
    simp only [slice_index_ok _ _ hk, Std.bind_ok, ← hv]
    by_cases h : j.val < v.val.length
    · obtain ⟨j1, hj1, hj1v⟩ := usize_succ_ok j (by scalar_tac)
      obtain ⟨b, hb', hbv⟩ := pos_comparable_spec pos v.val[j.val] hpos (hb _ (List.getElem_mem h))
      have htake : (v.val.take j1.val).map toPos =
          (v.val.take j.val).map toPos ++ [toPos v.val[j.val]] := by
        rw [hj1v, List.take_succ_eq_append_getElem h, List.map_append]
        rfl
      simp only [(vec_len_lt _ _).2 h, ite_true, vec_index_ok _ _ h, Std.bind_ok, hb']
      by_cases hbt : b = true
      · simp only [hbt, ite_true, Std.bind_ok, hj1, WP.spec_ok]
        refine ⟨⟨by omega, Or.inl ⟨by simp, toPos v.val[j.val], ?_,
          (posComparable_iff _ _).1 (hbv.1 hbt)⟩⟩, by omega⟩
        rw [htake]; simp
      · have hbf : b = false := by simpa using hbt
        have hnc : ¬ Comparable (toPos pos) (toPos v.val[j.val]) := fun c =>
          hbt (hbv.2 ((posComparable_iff _ _).2 c))
        simp only [hbf, Bool.false_eq_true, ite_false, Std.bind_ok, hj1, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [htake]
        rcases hinv with ⟨hk1, q, hq, hc⟩ | ⟨hk1, hall⟩
        · exact Or.inl ⟨hk1, q, List.mem_append_left _ hq, hc⟩
        · refine Or.inr ⟨hk1, fun q hq => ?_⟩
          rcases List.mem_append.1 hq with hq | hq
          · exact hall q hq
          · rw [List.mem_singleton.1 hq]; exact hnc
    · have h' : ¬ j < alloc.vec.Vec.len v := fun h'' => h ((vec_len_lt _ _).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      rw [show j.val = v.val.length by omega, List.take_length] at hinv
      exact hinv
  · exact ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩

/-- The search for the part with an obligation comparable to `pos`. -/
theorem search_ok (opp : Slice (alloc.vec.Vec DataPosition)) (pos : DataPosition)
    (hpos : Bounded pos) (hb : ∀ w ∈ opp.val, ∀ q ∈ w.val, Bounded q) :
    ∃ r, merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0_loop0 opp pos
        none 0#usize = ok r ∧
      (∀ k, r = some k → k < opp.val.length ∧ ∃ q ∈ oppPos opp.val k, Comparable (toPos pos) q) ∧
      (r = none → ∀ k < opp.val.length, ∀ q ∈ oppPos opp.val k, ¬ Comparable (toPos pos) q) := by
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0_loop0
  apply loop.spec_decr_nat (fun (p : Option Std.Usize × Std.Usize) => opp.val.length - p.2.val)
    (fun p => p.2.val ≤ opp.val.length ∧
      ((p.1 = none ∧ ∀ k < p.2.val, ∀ q ∈ oppPos opp.val k, ¬ Comparable (toPos pos) q) ∨
        (∃ k, p.1 = some k ∧ k < opp.val.length ∧
          ∃ q ∈ oppPos opp.val k, Comparable (toPos pos) q)))
  · rintro ⟨key, k⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv
    unfold merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0_loop0.body
    have hmax := opp.property
    by_cases h : k.val < opp.val.length
    · rcases hinv with ⟨rfl, hall⟩ | ⟨k', rfl, hk', hq⟩
      · obtain ⟨k1, hk1, hk1v⟩ := usize_succ_ok k (by scalar_tac)
        obtain ⟨r, hr, hrv⟩ := search_inner_ok opp pos k h hpos
          (hb _ (List.getElem_mem h))
        simp only [(slice_len_lt _ _).2 h, ite_true, core.option.Option.is_none, Option.isNone_none,
          hr, Std.bind_ok, hk1, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rcases hrv with ⟨rfl, hq⟩ | ⟨rfl, hnc⟩
        · exact Or.inr ⟨k, by simp, h, hq⟩
        · refine Or.inl ⟨rfl, fun k' hk' => ?_⟩
          rw [hk1v] at hk'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
          · exact hall k' hk'
          · exact hnc
      · simp only [(slice_len_lt _ _).2 h, ite_true, core.option.Option.is_none,
          Option.isNone_some, Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨fun k'' hk'' => by obtain rfl := Option.some.inj hk''; exact ⟨hk', hq⟩,
          fun e => absurd e (by simp)⟩
    · have h' : ¬ k < Slice.len opp := fun h'' => h ((slice_len_lt _ _).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      rcases hinv with ⟨rfl, hall⟩ | ⟨k', rfl, hk', hq⟩
      · exact ⟨fun k'' hk'' => absurd hk'' (by simp), fun _ k' hk' => hall k' (by omega)⟩
      · exact ⟨fun k'' hk'' => by obtain rfl := Option.some.inj hk''; exact ⟨hk', hq⟩,
          fun e => absurd e (by simp)⟩
  · exact ⟨by simp, Or.inl ⟨rfl, fun k hk => by simp at hk⟩⟩

theorem patterns_take_succ (rules : List Rule) (r : ℕ) (h : r < rules.length) :
    patterns (rules.take (r + 1)) = insert (toPat rules[r].lhs) (patterns (rules.take r)) := by
  unfold patterns
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.toFinset_append]
  ext p
  simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- The loop over the rules adds a fresh goal per rule at `pos`. -/
theorem rules_loop_ok (rules : Slice Rule) (pos : DataPosition) (goals : alloc.vec.Vec MatchGoal)
    (hlen : goals.val.length + rules.val.length ≤ Std.Usize.max) :
    ∃ goals1, merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0_loop1 rules pos
        goals 0#usize = ok goals1 ∧
      absGoals goals1.val = absGoals goals.val ∪ freshI (patterns rules.val) (toPos pos) ∧
      goals1.val.length = goals.val.length + rules.val.length ∧
      goals.val <+: goals1.val ∧
      (∀ r ∈ rules.val, ∃ g ∈ goals1.val, g.announcement.rule = r ∧
        toPos g.announcement.position = toPos pos ∧
        g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
          [(r.lhs, toPos pos)]) ∧
      ∀ g ∈ goals1.val, g ∈ goals.val ∨
        (g.announcement.rule ∈ rules.val ∧ toPos g.announcement.position = toPos pos ∧
          g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
            [(g.announcement.rule.lhs, toPos pos)]) := by
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0_loop1
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec MatchGoal × Std.Usize) => rules.val.length - p.2.val)
    (fun p => p.2.val ≤ rules.val.length ∧
      absGoals p.1.val = absGoals goals.val ∪
        freshI (patterns (rules.val.take p.2.val)) (toPos pos) ∧
      p.1.val.length = goals.val.length + p.2.val ∧
      goals.val <+: p.1.val ∧
      (∀ r ∈ rules.val.take p.2.val, ∃ g ∈ p.1.val, g.announcement.rule = r ∧
        toPos g.announcement.position = toPos pos ∧
        g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
          [(r.lhs, toPos pos)]) ∧
      ∀ g ∈ p.1.val, g ∈ goals.val ∨
        (g.announcement.rule ∈ rules.val ∧ toPos g.announcement.position = toPos pos ∧
          g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
            [(g.announcement.rule.lhs, toPos pos)]))
  · rintro ⟨acc, r⟩ ⟨hle, habs, hlacc, hpre, hrul, hfr⟩
    dsimp only at hle habs hlacc hpre hrul hfr
    unfold merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0_loop1.body
    dsimp only
    have hmax := rules.property
    by_cases h : r.val < rules.val.length
    · obtain ⟨r1, hr1, hr1v⟩ := usize_succ_ok r (by scalar_tac)
      set rr := rules.val[r.val] with hrr
      obtain ⟨de, hde, hdev⟩ := toPat_clone rr.lhs
      obtain ⟨dp, hdp, hdpv⟩ := pos_clone_ok pos
      obtain ⟨ru, hru, hruv⟩ := rule_clone rr
      obtain ⟨ob, hob, hobv⟩ := push_ok (alloc.vec.Vec.new MatchObligation)
        { pattern := de, position := dp } (by simp [alloc.vec.Vec.new]; scalar_tac)
      obtain ⟨acc', hacc', hacc'v⟩ := push_ok acc (⟨ob, ⟨ru, dp, 0#usize⟩⟩ : MatchGoal) (by omega)
      simp only [(slice_len_lt _ _).2 h, ite_true, slice_index_ok _ _ h, Std.bind_ok, ← hrr, hde,
        hdp, merc_sabre.set_automaton.automaton.MatchObligation.new, hob, hru, hacc', hr1,
        WP.spec_ok]
      have hob'' : ob.val = [{ pattern := de, position := dp }] := by
        simpa [alloc.vec.Vec.new] using hobv
      have hru' : ru = rr :=
        Result.ok_injective (hru.symm.trans (merc_sabre.rewrite_specification.Rule.clone_spec rr))
      have hdpt : toPos dp = toPos pos := by simp only [toPos_eq, hdpv]
      refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [hacc'v, hr1v, patterns_take_succ _ _ h]
        have hng : absGoal (⟨ob, ⟨ru, dp, 0#usize⟩⟩ : MatchGoal) =
            ⟨{⟨toPat rr.lhs, toPos pos⟩}, ⟨toPat rr.lhs, toPos pos⟩⟩ := by
          have hob' : ob.val = [{ pattern := de, position := dp }] := by
            simpa [alloc.vec.Vec.new] using hobv
          simp only [absGoal, hob', absAnn, List.map_cons, List.map_nil, absObl_eq,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, hdev, hruv, toPos_eq, hdpv]
        unfold absGoals at habs ⊢
        rw [List.map_append, List.toFinset_append, habs]
        simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, hng, freshI, Finset.image_insert]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      · rw [hacc'v, hr1v, List.length_append, hlacc, List.length_singleton]
        omega
      · rw [hacc'v]
        exact hpre.trans (List.prefix_append _ _)
      · intro r' hr'
        rw [hr1v, List.take_succ_eq_append_getElem h, List.mem_append, List.mem_singleton] at hr'
        rw [hacc'v]
        rcases hr' with hr' | rfl
        · obtain ⟨g, hg, h1, h2, h3⟩ := hrul r' hr'
          exact ⟨g, List.mem_append_left _ hg, h1, h2, h3⟩
        · refine ⟨⟨ob, ⟨ru, dp, 0#usize⟩⟩, List.mem_append_right _ (List.mem_singleton_self _),
            hru', hdpt, ?_⟩
          have hde' : de = rr.lhs :=
            Result.ok_injective (hde.symm.trans (merc_data.data_expression.inner.DataExpression.clone_spec rr.lhs))
          simp [hob'', hde', hdpt, hrr]
      · intro g hg
        rw [hacc'v] at hg
        rcases List.mem_append.1 hg with hg | hg
        · exact hfr g hg
        · rw [List.mem_singleton.1 hg]
          have hde' : de = rr.lhs :=
            Result.ok_injective (hde.symm.trans (merc_data.data_expression.inner.DataExpression.clone_spec rr.lhs))
          exact Or.inr ⟨show ru ∈ rules.val by rw [hru', hrr]; exact List.getElem_mem h, hdpt, by
            simp [hob'', hde', hru', hdpt]⟩
    · have h' : ¬ r < Slice.len rules := fun h'' => h ((slice_len_lt _ _).1 h'')
      simp only [h', ite_false, WP.spec_ok]
      have hr : r.val = rules.val.length := by omega
      rw [hr, List.take_length] at habs hrul
      exact ⟨habs, by rw [hlacc, hr], hpre, hrul, hfr⟩
  · refine ⟨by simp, ?_, by simp, List.prefix_refl _, by simp, fun g hg => Or.inl hg⟩
    show absGoals goals.val = absGoals goals.val ∪
      freshI (patterns (rules.val.take 0)) (toPos pos)
    simp [patterns, freshI]

/-- No part has an obligation at `l.j`. -/
def missB (opp : List (alloc.vec.Vec DataPosition)) (l : Position) (j : ℕ) : Bool :=
  (List.range opp.length).all fun k => decide (l ++ [j] ∉ oppPos opp k)

/-- The argument numbers below `i` at which no part has an obligation. -/
def missL (opp : List (alloc.vec.Vec DataPosition)) (l : Position) (i : ℕ) : List ℕ :=
  (List.range' 1 (i - 1)).filter (missB opp l)

/-- The fresh goals added to part `k` for the argument numbers below `i`. -/
def addedF (Ls : Finset (Pat F)) (opp : List (alloc.vec.Vec DataPosition)) (gl : List Std.Usize)
    (l : Position) (i k : ℕ) : State F :=
  ((Finset.range i).filter fun j => 1 ≤ j ∧ l ++ [j] ∈ oppPos opp k).biUnion fun j =>
    freshI Ls ((l ++ [j]).drop ((gl[k]?.map (·.val)).getD 0))

/-- The invariant of the loop of `add_fresh_match_goals` before the argument number `i`. -/
def FInv (rules : List Rule) (opp : List (alloc.vec.Vec DataPosition)) (gl : List Std.Usize)
    (l : Position) (arity : ℕ) (dests0 dests : List (DataPosition × GoalsOrInitial)) (i : ℕ) :
    Prop :=
  1 ≤ i ∧ i ≤ arity + 1 ∧ dests.length = dests0.length + (missL opp l i).length ∧
  List.Forall₂ (fun e j => toPos e.1 = l ++ [j] ∧ e.2 = .InitialState)
    (dests.drop dests0.length) (missL opp l i) ∧
  (∀ k < dests0.length, ∃ e0 e, dests0[k]? = some e0 ∧ dests[k]? = some e ∧ e.1 = e0.1 ∧
    ∃ gs0 gs, e0.2 = .Goals gs0 ∧ e.2 = .Goals gs ∧
      absGoals gs.val = absGoals gs0.val ∪ addedF (patterns rules) opp gl l i k ∧
      gs.val.length ≤ gs0.val.length + (i - 1) * rules.length ∧
      gs0.val <+: gs.val) ∧
  (∀ j, 1 ≤ j → j < i → ∀ k < dests0.length, l ++ [j] ∈ oppPos opp k →
    ∃ e gs, dests[k]? = some e ∧ e.2 = .Goals gs ∧ ∀ r ∈ rules, ∃ g ∈ gs.val,
      g.announcement.rule = r ∧
      toPos g.announcement.position = (l ++ [j]).drop ((gl[k]?.map (·.val)).getD 0) ∧
      g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
        [(r.lhs, toPos g.announcement.position)]) ∧
  ∀ k < dests0.length, ∀ e0 e gs0 gs, dests0[k]? = some e0 → dests[k]? = some e →
    e0.2 = .Goals gs0 → e.2 = .Goals gs → ∀ g ∈ gs.val, g ∈ gs0.val ∨
      (g.announcement.rule ∈ rules ∧ ∃ j, 1 ≤ j ∧ j < i ∧ l ++ [j] ∈ oppPos opp k ∧
        toPos g.announcement.position = (l ++ [j]).drop ((gl[k]?.map (·.val)).getD 0) ∧
        g.obligations.val.map (fun mo => (mo.pattern, toPos mo.position)) =
          [(g.announcement.rule.lhs, toPos g.announcement.position)])

theorem addedF_succ_of_not {Ls : Finset (Pat F)} {opp : List (alloc.vec.Vec DataPosition)}
    {gl : List Std.Usize} {l : Position} {i k : ℕ} (h : l ++ [i] ∉ oppPos opp k) :
    addedF Ls opp gl l (i + 1) k = addedF Ls opp gl l i k := by
  unfold addedF
  rw [Finset.range_add_one, Finset.filter_insert]
  simp [h]

theorem addedF_succ_of_mem {Ls : Finset (Pat F)} {opp : List (alloc.vec.Vec DataPosition)}
    {gl : List Std.Usize} {l : Position} {i k : ℕ} (hi : 1 ≤ i) (h : l ++ [i] ∈ oppPos opp k) :
    addedF Ls opp gl l (i + 1) k = addedF Ls opp gl l i k ∪
      freshI Ls ((l ++ [i]).drop ((gl[k]?.map (·.val)).getD 0)) := by
  unfold addedF
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [hi, h, and_self, ite_true, Finset.biUnion_insert]
  rw [Finset.union_comm]

theorem missL_succ (opp : List (alloc.vec.Vec DataPosition)) (l : Position) {i : ℕ} (hi : 1 ≤ i) :
    missL opp l (i + 1) = missL opp l i ++ (if missB opp l i then [i] else []) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  unfold missL
  simp only [Nat.add_sub_cancel, List.range'_concat, List.filter_append]
  rw [show 1 + 1 * m = m + 1 by omega]
  congr 1
  by_cases hb : missB opp l (m + 1) <;> simp [hb]

theorem missB_iff (opp : List (alloc.vec.Vec DataPosition)) (l : Position) (j : ℕ) :
    missB opp l j = true ↔ ∀ k < opp.length, l ++ [j] ∉ oppPos opp k := by
  simp [missB]

theorem missL_length_le (opp : List (alloc.vec.Vec DataPosition)) (l : Position) (i : ℕ) :
    (missL opp l i).length ≤ i - 1 := by
  unfold missL
  exact (List.length_filter_le _ _).trans (by simp)

/-- **`add_fresh_match_goals`** adds, for every argument number `i`, the fresh goals at `l.i` to
the part with an obligation there, or the initial state at `l.i` when there is none. -/
theorem add_fresh_ok (label : DataPosition) (arity : Std.Usize) (rules : Slice Rule)
    (opp : Slice (alloc.vec.Vec DataPosition)) (gl : Slice Std.Usize)
    (dests0 : alloc.vec.Vec (DataPosition × GoalsOrInitial))
    (hopp : opp.val.length = dests0.val.length) (hgl : gl.val.length = dests0.val.length)
    (hg0 : ∀ k < dests0.val.length, ∃ e0 gs0, dests0.val[k]? = some e0 ∧ e0.2 = .Goals gs0 ∧
      gs0.val.length + arity.val * rules.val.length ≤ Std.Usize.max)
    (hbq : ∀ w ∈ opp.val, ∀ q ∈ w.val, Bounded q)
    (hcmp : ∀ k j, ∀ q ∈ oppPos opp.val k, Comparable (toPos label ++ [j]) q →
      q = toPos label ++ [j])
    (huniq : ∀ k k' j, k < dests0.val.length → k' < dests0.val.length →
      toPos label ++ [j] ∈ oppPos opp.val k → toPos label ++ [j] ∈ oppPos opp.val k' → k = k')
    (hglk : ∀ k j (hk : k < gl.val.length), toPos label ++ [j] ∈ oppPos opp.val k →
      (gl.val[k]).val ≤ (toPos label).length + 1)
    (hlab : (toPos label).length + 1 < Std.Usize.max) (harity : arity.val + 1 < Std.Usize.max)
    (hn : dests0.val.length + arity.val ≤ Std.Usize.max) :
    ∃ dests, merc_sabre.set_automaton.automaton.State.add_fresh_match_goals label arity rules
        opp gl dests0 = ok dests ∧
      FInv rules.val opp.val gl.val (toPos label) arity.val dests0.val dests.val
        (arity.val + 1) := by
  have hbl : (idx label).length < Std.Usize.max := by
    have : (toPos label).length = (idx label).length := length_toPos label
    omega
  set n := dests0.val.length with hn_def
  set l := toPos label with hl
  obtain ⟨a1, ha1, ha1v⟩ := usize_succ_ok arity (by omega)
  apply exists_ok_of_spec
  unfold merc_sabre.set_automaton.automaton.State.add_fresh_match_goals
    merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec (DataPosition × GoalsOrInitial) × Std.Usize) =>
      arity.val + 1 - p.2.val)
    (fun p => FInv rules.val opp.val gl.val l arity.val dests0.val p.1.val p.2.val)
  · rintro ⟨ds, i⟩ ⟨hi1, hia, hlen, htail, hparts, hrul, htr⟩
    dsimp only at hi1 hia hlen htail hparts hrul htr
    unfold merc_sabre.set_automaton.automaton.State.add_fresh_match_goals_loop0.body
    simp only [ha1, Std.bind_ok]
    by_cases hlt : i.val < arity.val + 1
    · have hc : i < a1 := by rw [UScalar.lt_equiv]; omega
      obtain ⟨i2, hi2, hi2v⟩ := usize_succ_ok i (by omega)
      obtain ⟨pos, hpos, hposv⟩ := pos_clone_ok label
      obtain ⟨pos1, hpos1, hpos1v⟩ := pos_push_ok pos i (by rw [hposv]; exact hbl)
      have htp1 : toPos pos1 = l ++ [i.val] := by
        rw [toPos_eq, hpos1v, hposv, List.map_append, ← toPos_eq]; rfl
      have hb1 : Bounded pos1 := by
        rw [bounded_iff, htp1]; simp only [List.length_append, List.length_singleton]; omega
      obtain ⟨r, hr, hrs, hrn⟩ := search_ok opp pos1 hb1 hbq
      simp only [hc, ite_true, hpos, hpos1, hr, Std.bind_ok]
      have hmissle := missL_length_le opp.val l i.val
      cases r with
      | none =>
        have hmiss : ∀ k < n, l ++ [i.val] ∉ oppPos opp.val k := by
          intro k hk hm
          exact hrn rfl k (by omega) _ hm (by rw [htp1]; exact Or.inl (List.prefix_refl _))
        have hmb : missB opp.val l i.val = true := (missB_iff _ _ _).2 (fun k hk => hmiss k (by omega))
        obtain ⟨ds', hds', hds'v⟩ := push_ok ds (pos1, .InitialState) (by omega)
        simp only [hds', hi2, Std.bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
        · rw [hds'v, hi2v, missL_succ _ _ hi1, hmb]
          simp only [List.length_append, List.length_singleton, ↓reduceIte, hlen]
          omega
        · rw [hds'v, hi2v, missL_succ _ _ hi1, hmb]
          simp only [↓reduceIte]
          rw [List.drop_append_of_le_length (by omega)]
          exact List.rel_append htail (List.Forall₂.cons ⟨htp1, rfl⟩ List.Forall₂.nil)
        · intro k hk
          obtain ⟨e0, e, he0, he, he1, gs0, gs, hgs0, hgs, habs, hgl', hpre0⟩ := hparts k hk
          refine ⟨e0, e, he0, ?_, he1, gs0, gs, hgs0, hgs, ?_, ?_, hpre0⟩
          · rw [hds'v, List.getElem?_append_left (by omega)]; exact he
          · rw [hi2v, addedF_succ_of_not (hmiss k hk)]; exact habs
          · rw [hi2v]
            have : (i.val - 1) * rules.val.length ≤ (i.val + 1 - 1) * rules.val.length := Nat.mul_le_mul_right _ (by omega)
            omega
        · intro j hj1 hj k hk hm
          rw [hi2v] at hj
          by_cases hji : j < i.val
          · obtain ⟨e, gs, he, hgs, hr⟩ := hrul j hj1 hji k hk hm
            exact ⟨e, gs, by rw [hds'v, List.getElem?_append_left (by omega)]; exact he, hgs, hr⟩
          · have hji' : j = i.val := by omega
            subst hji'
            exact absurd hm (hmiss k hk)
        · intro k hk e0 e gs0 gs he0 he hgs0 hgs g hg
          have he' : ds.val[k]? = some e := by
            rw [hds'v, List.getElem?_append_left (by omega)] at he; exact he
          rcases htr k hk e0 e gs0 gs he0 he' hgs0 hgs g hg with h | ⟨h1, j, hj1, hj, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, j, hj1, by rw [hi2v]; omega, h2, h3⟩
      | some key =>
        obtain ⟨hkey, q, hq, hqc⟩ := hrs key rfl
        rw [htp1] at hqc
        have hqe := hcmp key.val i.val q hq hqc
        rw [hqe] at hq
        have hkn : key.val < n := by omega
        have hmb : missB opp.val l i.val = false := by
          by_contra hc'
          have := (missB_iff _ _ _).1 (by simpa using hc') key.val hkey
          exact this hq
        have hkgl : key.val < gl.val.length := by omega
        have hglv := hglk key.val i.val hkgl hq
        obtain ⟨s, hs, hsv⟩ := indices_ok pos1 hb1
        have hle : (gl.val[key.val]).val ≤ s.length := by
          simp only [Slice.length, hsv]
          have : (toPos pos1).length = (idx pos1).length := length_toPos pos1
          rw [htp1] at this
          simp only [List.length_append, List.length_singleton] at this
          omega
        obtain ⟨v, hv, hvl⟩ := smallvec.SmallVec.from_usize_spec
          (ArrayT4.Insts.SmallvecArray Std.Usize) (s.drop gl.val[key.val])
        have htp2 : toPos ({ indices := v } : DataPosition) =
            (l ++ [i.val]).drop (gl.val[key.val]).val := by
          rw [← htp1]
          simp only [toPos, hvl, Slice.getElem!_val_drop, hsv, List.map_drop]
          rfl
        have hkds : key.val < ds.val.length := by omega
        obtain ⟨e0, e, he0, he, he1, gs0, gs, hgs0, hgs, habs, hgsl, hpre0⟩ := hparts key.val hkn
        have hdk : ds.val[key.val] = e := by
          rw [List.getElem?_eq_getElem hkds] at he; exact Option.some.inj he
        obtain ⟨e0', gs0', he0', hgs0', hgsz⟩ := hg0 key.val hkn
        rw [he0] at he0'
        obtain rfl := Option.some.inj he0'
        rw [hgs0] at hgs0'
        cases hgs0'
        have hRl : gs.val.length + rules.val.length ≤ Std.Usize.max := by
          have h1 : (i.val - 1) * rules.val.length + rules.val.length ≤ arity.val * rules.val.length := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨goals1, hgoals1, habs1, hlen1, hpre1, hrules1, hfr1⟩ := rules_loop_ok rules ⟨v⟩ gs hRl
        have he' : e = (e.1, .Goals gs) := by rw [← hgs]
        simp only [slice_index_ok _ _ hkgl, hs, Std.bind_ok, Slice.index_SliceIndexRangeFromUsizeSliceInst,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index, ite_eq_left hle,
          merc_sabre.utilities.data_position.DataPosition.new,
          merc_sabre.utilities.position.ExplicitPosition.new, hv,
          vec_index_mut_ok _ _ hkds, hdk, uncurry_eq]
        rw [he']
        simp only [hgoals1, hi2, Std.bind_ok, WP.spec_ok]
        have hset : (ds.set key (e.1, .Goals goals1)).val =
            ds.val.set key.val (e.1, .Goals goals1) := alloc.vec.Vec.set_val_eq _ _ _
        refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
        · rw [hset, List.length_set, hlen, hi2v, missL_succ _ _ hi1]
          simp [hmb]
        · rw [hset, hi2v, missL_succ _ _ hi1]
          simp only [hmb, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          rw [List.drop_set_of_lt (by omega)]
          exact htail
        · intro k hk
          obtain ⟨e0k, ek, he0k, hek, he1k, gs0k, gsk, hgs0k, hgsk, habsk, hglk', hprek⟩ := hparts k hk
          by_cases hkk : k = key.val
          · subst hkk
            rw [he0] at he0k
            obtain rfl := Option.some.inj he0k
            refine ⟨e0, (e.1, .Goals goals1), he0, ?_, he1, gs0, goals1, hgs0, rfl, ?_, ?_, hpre0.trans hpre1⟩
            · rw [hset, List.getElem?_set_self hkds]
            · rw [habs1, habs, hi2v, addedF_succ_of_mem hi1 hq, htp2,
                List.getElem?_eq_getElem hkgl]
              simp only [Option.map_some, Option.getD_some, Finset.union_assoc]
            · rw [hlen1, hi2v]
              have : (i.val - 1) * rules.val.length + rules.val.length = (i.val + 1 - 1) * rules.val.length := by
                rw [← Nat.succ_mul]; congr 1; omega
              omega
          · have hnot : l ++ [i.val] ∉ oppPos opp.val k := fun hm =>
              hkk (huniq k key.val i.val hk hkn hm hq)
            refine ⟨e0k, ek, he0k, ?_, he1k, gs0k, gsk, hgs0k, hgsk, ?_, ?_, hprek⟩
            · rw [hset, List.getElem?_set_ne (Ne.symm hkk)]; exact hek
            · rw [hi2v, addedF_succ_of_not hnot]; exact habsk
            · rw [hi2v]
              have : (i.val - 1) * rules.val.length ≤ (i.val + 1 - 1) * rules.val.length := Nat.mul_le_mul_right _ (by omega)
              omega
        · intro j hj1 hj k hk hm
          rw [hi2v] at hj
          by_cases hji : j < i.val
          · obtain ⟨ek, gsk, hek, hgsk, hrk⟩ := hrul j hj1 hji k hk hm
            by_cases hkk : k = key.val
            · subst hkk
              rw [he] at hek
              obtain rfl := Option.some.inj hek
              rw [hgs] at hgsk
              cases hgsk
              refine ⟨(e.1, .Goals goals1), goals1, by rw [hset, List.getElem?_set_self hkds], rfl,
                fun r hr => ?_⟩
              obtain ⟨g, hg, h1, h2, h3⟩ := hrk r hr
              exact ⟨g, hpre1.subset hg, h1, h2, h3⟩
            · exact ⟨ek, gsk, by rw [hset, List.getElem?_set_ne (Ne.symm hkk)]; exact hek, hgsk, hrk⟩
          · have hji' : j = i.val := by omega
            subst hji'
            have hkk : k = key.val := huniq k key.val i.val hk hkn hm hq
            subst hkk
            refine ⟨(e.1, .Goals goals1), goals1, by rw [hset, List.getElem?_set_self hkds], rfl,
              fun r hr => ?_⟩
            obtain ⟨g, hg, h1, h2, h3⟩ := hrules1 r hr
            refine ⟨g, hg, h1, ?_, by rw [h3, h2]⟩
            rw [h2, htp2]
            simp [List.getElem?_eq_getElem hkgl]
        · intro k hk e0k ek gs0k gsk he0k hek hgs0k hgsk g hg
          by_cases hkk : k = key.val
          · subst hkk
            rw [hset, List.getElem?_set_self hkds] at hek
            obtain rfl := Option.some.inj hek
            cases hgsk
            rcases hfr1 g hg with h | ⟨h1, h2, h3⟩
            · rcases htr key.val hk e0k e gs0k gs he0k he hgs0k hgs g h with
                h' | ⟨h1', j, hj1, hj, h2', h3'⟩
              · exact Or.inl h'
              · exact Or.inr ⟨h1', j, hj1, by rw [hi2v]; omega, h2', h3'⟩
            · refine Or.inr ⟨h1, i.val, hi1, by rw [hi2v]; omega, hq, ?_, ?_⟩
              · rw [h2, htp2]
                simp [List.getElem?_eq_getElem hkgl]
              · rw [h3, h2]
          · have he' : ds.val[k]? = some ek := by
              rw [hset, List.getElem?_set_ne (Ne.symm hkk)] at hek; exact hek
            rcases htr k hk e0k ek gs0k gsk he0k he' hgs0k hgsk g hg with
              h | ⟨h1, j, hj1, hj, h2, h3⟩
            · exact Or.inl h
            · exact Or.inr ⟨h1, j, hj1, by rw [hi2v]; omega, h2, h3⟩
    · have hc : ¬ i < a1 := by rw [UScalar.lt_equiv]; omega
      simp only [hc, ite_false, WP.spec_ok]
      have hi : i.val = arity.val + 1 := by omega
      rw [← hi]
      exact ⟨hi1, hia, hlen, htail, hparts, hrul, htr⟩
  · refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp [missL]
    · simp [missL]
    · intro k hk
      obtain ⟨e0, gs0, he0, hgs0, -⟩ := hg0 k hk
      refine ⟨e0, e0, he0, he0, rfl, gs0, gs0, hgs0, hgs0, ?_, by simp, List.prefix_refl _⟩
      have : addedF (patterns rules.val) opp.val gl.val l (1#usize).val k = ∅ := by
        unfold addedF
        simp [Finset.filter_singleton]
      rw [this, Finset.union_empty]
    · intro j hj1 hj
      have : j < 1 := by simpa using hj
      omega
    · intro k hk e0 e gs0 gs he0 he hgs0 hgs g hg
      rw [he0] at he
      obtain rfl := Option.some.inj he
      rw [hgs0] at hgs
      cases hgs
      exact Or.inl hg

end MercVerified.Sabre.Proofs
