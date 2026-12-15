module

public import MercLib.Algorithms.Rewriting.Sabre
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonBase_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonNode_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonEval_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonPath_Proofs
import all MercLib.Theory.Rewriting.Proofs.ConfigTerm_Proofs
import all MercLib.Theory.Rewriting.Proofs.ConfigTree_Proofs

/-! Machine-generated; may be freely edited or regenerated (see AGENTS.md).

Lemmas 2 and 3 and Corollaries 1 and 2 of [Bouwman2023], and termination, for the rewrite
procedures of `MercLib.Algorithms.Rewriting.Sabre`. The invariants follow the proofs of the paper;
the loops are related to the transition relations through `run1` and `run2`, which unfold the
iterations one by one. -/

namespace MercLib.Sabre

open SetAutomaton

variable {F V ι : Type} [DecidableEq F] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {P : Position → F → Goal F → Goal F → Prop} [∀ l f, DecidableRel (P l f)]
  {ar : F → ℕ} {L : State F → Position} {R : ι → Rule F V}

omit [DecidableEq F] [DecidableEq V] in
/-- `toPat` keeps the number of arguments. -/
private theorem toPatArgs_length : ∀ args : List (Tm F V), (Tm.toPatArgs args).length = args.length
  | [] => rfl
  | _ :: as => by simp [Tm.toPatArgs, toPatArgs_length as]

omit [DecidableEq F] [DecidableEq V] in
mutual
/-- `toPat` preserves the arities. -/
private theorem toPat_wf : ∀ l : Tm F V, l.WF ar → l.toPat.WF ar
  | .var _, _ => by simp [Tm.toPat, Pat.WF]
  | .app f args, h => by
    simp only [Tm.toPat, Pat.WF]
    exact ⟨(toPatArgs_length args).trans h.1, toPatArgs_wf args h.2⟩
private theorem toPatArgs_wf : ∀ args : List (Tm F V), Tm.WFArgs ar args →
    Pat.WFArgs ar (Tm.toPatArgs args)
  | [], _ => by simp [Tm.toPatArgs, Pat.WFArgs]
  | a :: as, h => by
    simp only [Tm.toPatArgs, Pat.WFArgs]
    exact ⟨toPat_wf a h.1, toPatArgs_wf as h.2⟩
end

omit [DecidableEq F] [DecidableEq V] in
/-- The left-hand side of a well-formed rule is a pattern other than `ω` that respects the arities. -/
private theorem lhs_pattern {r : Rule F V} (h : r.WF ar) : r.lhs.toPat ≠ .omega ∧ r.lhs.toPat.WF ar := by
  refine ⟨?_, toPat_wf _ h.2.1⟩
  have hv := h.1
  cases hl : r.lhs with
  | var x => rw [hl] at hv; exact (hv trivial).elim
  | app f args => simp [Tm.toPat]

omit [DecidableEq V] [DecidableEq ι] in
/-- The assumptions of the set automaton theorems, for a ground term. -/
private theorem hyp_of (hR : PartitionAdmissible P) (hL : AdmissibleBy P ar (lhss R) L)
    (hne : Nonempty ι) (hw : ∀ i, (R i).WF ar) {t : Pat F} (ht : t.Closed ∧ t.WF ar) :
    Hyp P ar (lhss R) L t := by
  refine ⟨hR, hL, ?_, ?_, ht.1, ht.2⟩
  · obtain ⟨i⟩ := hne
    exact ⟨_, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  · intro l hl
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
    exact lhs_pattern (hw i)

omit [DecidableEq F] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
/-- A ground term whose pre-matches all fail their check is a normal form. -/
private theorem normal_of_complete (_hw : ∀ i, (R i).WF ar) {t : Pat F} (_ht : t.Closed ∧ t.WF ar)
    (h : ∀ i q, q ∈ t.dom → (R i).lhs.toPat.Matches t q →
      ¬ ∃ u, t.at q = some u ∧ Consistent (R i).lhs u ∧ (R i).holds u = true) :
    Relation.Normal (Step R) t := by
  rintro ⟨t', i, p, hs⟩
  obtain ⟨u, hu, hpre, hc, hh⟩ := check_of_rewritesAt hs
  have hdom : p ∈ t.dom := (Pat.mem_dom_iff _ _).2 (by simp [hu])
  exact h i p hdom ((matches_at_iff hu).2 hpre) ⟨u, hu, hc, hh⟩

/-! ## Algorithm 1 -/

/-- One iteration of the loop of `normalize`, after the test. -/
private def body1 (select : CT F → Finset (RuleAt ι) → Action F ι) (σ : Conf1 F ι) :
    Conf1 F ι :=
  match select σ.ct σ.reds with
  | .grow c => ⟨σ.term, σ.reds ∪ ruleMatches ar L R σ.term c, σ.ct.grow P ar (lhss R) L σ.term c⟩
  | .rewrite r => ⟨contract R σ.term r.rule r.pos,
      σ.reds \ (σ.ct.subNodes L r.pos).biUnion (ruleMatches ar L R σ.term), σ.ct.prune L r.pos⟩
  | .check _ => σ

/-- The loop of `normalize`, from the configuration `σ`. -/
private def run1 (select : CT F → Finset (RuleAt ι) → Action F ι) :
    ℕ → Conf1 F ι → Option (Pat F)
  | 0, _ => none
  | k + 1, σ =>
    if σ.ct.buds = ∅ ∧ σ.reds = ∅ then some σ.term
    else run1 select k (body1 (P := P) (ar := ar) (L := L) (R := R) select σ)

/-- `normalize` is `run1` from the initial configuration. -/
private theorem normalize_eq (select : CT F → Finset (RuleAt ι) → Action F ι) (fuel : ℕ)
    (t₀ : Pat F) :
    normalize P ar L R select fuel t₀ = run1 (P := P) (ar := ar) (L := L) (R := R) select fuel
      (init1 R t₀) := by
  unfold normalize
  simp only [Id.run]
  conv_rhs => rw [← List.length_range (n := fuel)]
  generalize List.range fuel = xs
  have e : init1 (ι := ι) R t₀ = ⟨((none : Option (Option (Pat F))), t₀, (∅ : Finset (RuleAt ι)), CT.bud (initial (lhss R)) []).2.1,
      ((none : Option (Option (Pat F))), t₀, (∅ : Finset (RuleAt ι)), CT.bud (initial (lhss R)) []).2.2.1,
      ((none : Option (Option (Pat F))), t₀, (∅ : Finset (RuleAt ι)), CT.bud (initial (lhss R)) []).2.2.2⟩ := rfl
  rw [e]
  have h1 : ((none : Option (Option (Pat F))), t₀, (∅ : Finset (RuleAt ι)), CT.bud (initial (lhss R)) []).1 = none := rfl
  generalize ((none : Option (Option (Pat F))), t₀, (∅ : Finset (RuleAt ι)), CT.bud (initial (lhss R)) []) = s0 at h1 ⊢
  obtain ⟨o, t, reds, ct⟩ := s0
  subst h1
  induction xs generalizing t reds ct with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.length_cons, run1]
    by_cases hf : ct.buds = ∅ ∧ reds = ∅
    · simp [hf]; rfl
    · simp only [hf, ite_false]
      cases h : select ct reds <;> simp [body1, h, ih]

/-- With a valid strategy, an iteration on a configuration that is not final is a step. -/
private theorem body1_step {select : CT F → Finset (RuleAt ι) → Action F ι}
    (hv : ValidSelect1 select) {σ : Conf1 F ι} (hσ : ¬ (σ.ct.buds = ∅ ∧ σ.reds = ∅)) :
    Step1 P ar L R σ (body1 (P := P) (ar := ar) (L := L) (R := R) select σ) := by
  have hne : σ.ct.buds.Nonempty ∨ σ.reds.Nonempty := by
    by_contra hc
    simp only [not_or, Finset.not_nonempty_iff_eq_empty] at hc
    exact hσ hc
  obtain ⟨t, reds, ct⟩ := σ
  rcases hv ct reds hne with ⟨c, hc, e⟩ | ⟨r, hr, e⟩
  · simp only [body1, e]; exact Step1.grow hc
  · simp only [body1, e]; exact Step1.rewrite hr

/-- **Lemma 2, maintenance.** -/
private theorem inv1_step (hS : LinearSystem P ar L R) {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar)
    {σ σ' : Conf1 F ι} (hI : Inv1 P ar L R t₀ σ) (hs : Step1 P ar L R σ σ') :
    Inv1 P ar L R t₀ σ' := by
  obtain ⟨hR, hL, hne, hrules⟩ := hS
  have hw : ∀ i, (R i).WF ar := fun i => (hrules i).1
  cases hs with
  | @grow t reds ct c hc =>
    obtain ⟨hsteps, hfrag, hreds⟩ := hI
    have H := hyp_of hR hL hne hw (steps_ground hw h0 hsteps)
    obtain ⟨hf', hn'⟩ := grow_fragment H hfrag hc
    refine ⟨hsteps, hf', ?_⟩
    dsimp only at hreds ⊢
    rw [hn', Finset.biUnion_insert, hreds, Finset.union_comm]
  | @rewrite t reds ct r hr =>
    obtain ⟨hsteps, hfrag, hreds⟩ := hI
    dsimp only at hsteps hfrag hreds ⊢
    have hg := steps_ground hw h0 hsteps
    have H := hyp_of hR hL hne hw hg
    -- the redex is a node's match, hence a pre-match of `t`
    have hr' := hr
    rw [hreds, Finset.mem_biUnion] at hr'
    obtain ⟨n, hn, hrn⟩ := hr'
    have hnn := fragment_node hfrag (Finset.mem_union_left _ hn)
    obtain ⟨hdom, hmatch⟩ := ruleMatches_sound H hnn hrn
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((Pat.mem_dom_iff _ _).1 hdom)
    have huw : u.WF ar := Pat.at_wf _ _ _ hg.2 hu
    have hstep : RewritesAt R t r.rule r.pos (contract R t r.rule r.pos) :=
      rewritesAt_contract (hw r.rule) hu huw ((matches_at_iff hu).1 hmatch)
        (consistent_of_linear (hrules r.rule).2.1 u) (by simp [Rule.holds, (hrules r.rule).2.2])
    -- the nodes that survive the prune read the same symbols in the new term
    have hcon : contract R t r.rule r.pos =
        replace t r.pos ((R r.rule).rhs.subst ((R r.rule).lhs.matchSubst u)) := by
      simp [contract, hu]
    have hagree : ∀ m ∈ (ct.prune L r.pos).nodes,
        headAt (contract R t r.rule r.pos) (m.pos ++ L m.state) = headAt t (m.pos ++ L m.state) := by
      intro m hm
      rw [hcon]
      exact headAt_replace_of_not_prefix (prune_not_below H hfrag hdom hm)
    refine ⟨hsteps.tail ⟨r.rule, r.pos, hstep⟩, prune_fragment hfrag hagree, ?_⟩
    rw [Finset.biUnion_congr rfl fun m hm => ruleMatches_congr (hagree m hm)]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hxs⟩
      rw [hreds, Finset.mem_biUnion] at hx
      obtain ⟨m, hm, hxm⟩ := hx
      rw [← nodes_prune_union ct r.pos, Finset.mem_union] at hm
      rcases hm with hm | hm
      · exact ⟨m, hm, hxm⟩
      · exact (hxs ⟨m, hm, hxm⟩).elim
    · rintro ⟨m, hm, hxm⟩
      have hmn : m ∈ ct.nodes := by
        rw [← nodes_prune_union ct r.pos]; exact Finset.mem_union_left _ hm
      refine ⟨hreds ▸ Finset.mem_biUnion.2 ⟨m, hmn, hxm⟩, ?_⟩
      rintro ⟨a, ha, hxa⟩
      have han : a ∈ ct.nodes := by
        rw [← nodes_prune_union ct r.pos]; exact Finset.mem_union_right _ ha
      have hma := fragment_node hfrag (Finset.mem_union_left _ hmn)
      have e := ruleMatches_unique H (fragment_node hfrag (Finset.mem_union_left _ han)) hma hxa hxm
      subst e
      obtain ⟨a₀, ha₀, eq, hp⟩ := subNodes_path hfrag ha
      exact prune_no_inspector H hfrag hm (path_root ha₀) hp eq

/-- **Lemma 2.** -/
public theorem linearInvariant : LinearInvariant P ar L R := by
  intro hS t₀ hc hw
  refine ⟨⟨.refl, FragmentAt.bud _ _, rfl⟩, fun σ σ' hI hs => inv1_step hS ⟨hc, hw⟩ hI hs⟩

/-- The loop of Algorithm 1 only returns from a configuration that satisfies the invariant and is
final. -/
private theorem run1_final (hS : LinearSystem P ar L R)
    {select : CT F → Finset (RuleAt ι) → Action F ι} (hv : ValidSelect1 select)
    {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar) :
    ∀ k (σ : Conf1 F ι) t, Inv1 P ar L R t₀ σ →
      run1 (P := P) (ar := ar) (L := L) (R := R) select k σ = some t →
      ∃ σ', Inv1 P ar L R t₀ σ' ∧ σ'.ct.buds = ∅ ∧ σ'.reds = ∅ ∧ σ'.term = t := by
  intro k
  induction k with
  | zero => intro σ t _ h; simp [run1] at h
  | succ k ih =>
    intro σ t hI h
    simp only [run1] at h
    split at h
    · rename_i hf
      exact ⟨σ, hI, hf.1, hf.2, Option.some.inj h⟩
    · rename_i hf
      exact ih _ t (inv1_step hS h0 hI (body1_step hv hf)) h

/-- **Corollary 1.** -/
public theorem linearCorrect : LinearCorrect P ar L R := by
  intro hS select hv t₀ hc hw fuel t h
  rw [normalize_eq] at h
  obtain ⟨σ, ⟨hsteps, hfrag, hreds⟩, hb, he, rfl⟩ :=
    run1_final hS hv ⟨hc, hw⟩ fuel _ t (((linearInvariant hS t₀ hc hw).1)) h
  obtain ⟨hR, hL, hne, hrules⟩ := hS
  have hwr : ∀ i, (R i).WF ar := fun i => (hrules i).1
  have hg := steps_ground hwr ⟨hc, hw⟩ hsteps
  have H := hyp_of hR hL hne hwr hg
  refine ⟨hsteps, normal_of_complete hwr hg fun i q hq hm => ?_⟩
  obtain ⟨n, hn, hin⟩ := ruleMatches_complete H hq hm
  have : ⟨i, q⟩ ∈ σ.reds := hreds ▸ Finset.mem_biUnion.2 ⟨n, fragment_complete H hfrag hb hn, hin⟩
  rw [he] at this
  simp at this

/-! ### Termination -/

omit [DecidableEq V] [DecidableEq ι] in
/-- The evaluation tree of a ground term is finite: its nodes inspect distinct positions of the
term. -/
private theorem nodes_finite {t : Pat F} (H : Hyp P ar (lhss R) L t) :
    {n | NodeBy P ar (lhss R) L t n}.Finite :=
  Set.Finite.of_finite_image (t.dom.finite_toSet.subset (by
      rintro _ ⟨n, hn, rfl⟩
      exact (inspects_once H).mapsTo hn)) (inspects_once H).injOn

/-- The number of nodes of the evaluation tree of `t` that are not yet nodes of `ct`. -/
private noncomputable def missing (P : Position → F → Goal F → Goal F → Prop)
    [∀ l f, DecidableRel (P l f)] (ar : F → ℕ) (L : State F → Position) (R : ι → Rule F V)
    (t : Pat F) (ct : CT F) : ℕ :=
  ({n | NodeBy P ar (lhss R) L t n} \ (ct.nodes : Set (Config F))).ncard

omit [DecidableEq V] [DecidableEq ι] in
/-- Growing a bud of a fragment adds a node of the evaluation tree. -/
private theorem grow_missing {t : Pat F} (H : Hyp P ar (lhss R) L t) {ct : CT F}
    (hfrag : IsFragment P ar (lhss R) L t ct) {c : Config F} (hc : c ∈ ct.buds) :
    missing P ar L R t (ct.grow P ar (lhss R) L t c) < missing P ar L R t ct := by
  obtain ⟨-, hn'⟩ := grow_fragment H hfrag hc
  have hcn : NodeBy P ar (lhss R) L t c := fragment_node hfrag (Finset.mem_union_right _ hc)
  have hcN : c ∉ ct.nodes := Finset.disjoint_left.1 (buds_disjoint_nodes H hfrag) hc
  unfold missing
  rw [hn']
  apply Set.ncard_lt_ncard _ ((nodes_finite H).sdiff)
  refine ⟨Set.sdiff_subset_sdiff_right (by simp), fun h => ?_⟩
  have := h ⟨hcn, by simpa using hcN⟩
  simp at this

/-- A redex of Algorithm 1 is a rewrite step. -/
private theorem redex1_step (hS : LinearSystem P ar L R) {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar)
    {t : Pat F} {reds : Finset (RuleAt ι)} {ct : CT F}
    (hI : Inv1 P ar L R t₀ ⟨t, reds, ct⟩) {r : RuleAt ι} (hr : r ∈ reds) :
    Step R t (contract R t r.rule r.pos) := by
  obtain ⟨hR, hL, hne, hrules⟩ := hS
  have hw : ∀ i, (R i).WF ar := fun i => (hrules i).1
  obtain ⟨hsteps, hfrag, hreds⟩ := hI
  dsimp only at hsteps hfrag hreds
  have hg := steps_ground hw h0 hsteps
  have H := hyp_of hR hL hne hw hg
  rw [hreds, Finset.mem_biUnion] at hr
  obtain ⟨n, hn, hrn⟩ := hr
  have hnn := fragment_node hfrag (Finset.mem_union_left _ hn)
  obtain ⟨hdom, hmatch⟩ := ruleMatches_sound H hnn hrn
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((Pat.mem_dom_iff _ _).1 hdom)
  have huw : u.WF ar := Pat.at_wf _ _ _ hg.2 hu
  exact ⟨r.rule, r.pos, rewritesAt_contract (hw r.rule) hu huw ((matches_at_iff hu).1 hmatch)
    (consistent_of_linear (hrules r.rule).2.1 u) (by simp [Rule.holds, (hrules r.rule).2.2])⟩

/-- From a configuration satisfying the invariant whose term has no infinite rewrite sequence, the
loop of Algorithm 1 ends: lexicographically, a rewrite is a step of the term and a grow step adds
a node of the (finite) evaluation tree. -/
private theorem run1_terminates (hS : LinearSystem P ar L R)
    {select : CT F → Finset (RuleAt ι) → Action F ι} (hv : ValidSelect1 select)
    {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar) :
    ∀ t, Acc (fun a b => Step R b a) t → ∀ (m : ℕ) (σ : Conf1 F ι), σ.term = t →
      Inv1 P ar L R t₀ σ → missing P ar L R t σ.ct = m →
      ∃ k, (run1 (P := P) (ar := ar) (L := L) (R := R) select k σ).isSome := by
  intro t ht
  induction ht with
  | intro t _ ih =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro σ hσt hI hm
      by_cases hf : σ.ct.buds = ∅ ∧ σ.reds = ∅
      · exact ⟨1, by simp [run1, hf]⟩
      · suffices h : ∃ k, (run1 (P := P) (ar := ar) (L := L) (R := R) select k
            (body1 (P := P) (ar := ar) (L := L) (R := R) select σ)).isSome by
          obtain ⟨k, hk⟩ := h
          exact ⟨k + 1, by simp only [run1, hf, ite_false]; exact hk⟩
        have hs := body1_step (P := P) (ar := ar) (L := L) (R := R) hv hf
        have hI' := inv1_step hS h0 hI hs
        generalize body1 (P := P) (ar := ar) (L := L) (R := R) select σ = σ' at hs hI'
        cases hs with
        | @grow t' reds ct c hc =>
          dsimp only at hσt
          subst hσt
          obtain ⟨hR, hL, hne, hrules⟩ := hS
          have hw : ∀ i, (R i).WF ar := fun i => (hrules i).1
          have H := hyp_of hR hL hne hw (steps_ground hw h0 hI.1)
          exact ihm _ (hm ▸ grow_missing H hI.2.1 hc) _ rfl hI' rfl
        | @rewrite t' reds ct r hr =>
          dsimp only at hσt
          subst hσt
          exact ih _ (redex1_step hS h0 hI hr) _ _ rfl hI' rfl

/-- **Termination of Algorithm 1.** -/
public theorem linearTerminates : LinearTerminates P ar L R := by
  intro hS select hv t₀ hc hw hacc
  obtain ⟨k, hk⟩ := run1_terminates hS hv ⟨hc, hw⟩ t₀ hacc _ (init1 R t₀) rfl
    (linearInvariant hS t₀ hc hw).1 rfl
  exact ⟨k, by rw [normalize_eq]; exact hk⟩

/-! ## Algorithm 2 -/

/-! ### Lemma 3 -/

omit [DecidableEq F] in
/-- A match that is not of a guarded rule is of a linear unconditional rule. -/
private theorem unguarded {r : Rule F V} (h : r.guarded = false) : r.lhs.Linear ∧ r.cond = none := by
  simp only [Rule.guarded, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
/-- The check passes exactly when the pre-match is consistent and its condition holds. -/
private theorem sideCheck_iff {t : Pat F} {r : RuleAt ι} :
    sideCheck R t r = true ↔ ∃ u, t.at r.pos = some u ∧ Consistent (R r.rule).lhs u ∧
      (R r.rule).holds u = true := by
  unfold sideCheck
  cases t.at r.pos <;> simp

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- `contract` replaces by a term that respects the arities. -/
private theorem contract_replace {i : ι} (hR : (R i).WF ar) {t u : Pat F} {p : Position}
    (hu : t.at p = some u) (hw : u.WF ar) (hpre : (R i).lhs.toPat.Matches u [])
    (hc : Consistent (R i).lhs u) : ∃ v : Pat F, v.WF ar ∧ contract R t i p = replace t p v := by
  refine ⟨(R i).rhs.subst ((R i).lhs.matchSubst u), ?_, by simp [contract, hu]⟩
  refine subst_wf hR.2.2.1 fun x hx => wf_of_subst_wf (l := (R i).lhs) ?_ x (hR.2.2.2 x hx)
  rw [subst_matchSubst hR.2.1 hw hpre hc]
  exact hw

omit [DecidableEq V] in
/-- The matches of the nodes of a fragment, minus those of the nodes of `ct[q]`, are the matches
of the nodes of the pruned tree (each match belongs to a single node). -/
private theorem sdiff_subNodes {t : Pat F} (H : Hyp P ar (lhss R) L t) {ct : CT F}
    (hfrag : IsFragment P ar (lhss R) L t ct) {G : Config F → Finset (RuleAt ι)}
    (hG : ∀ n, G n ⊆ ruleMatches ar L R t n) (q : Position) :
    ct.nodes.biUnion G \ (ct.subNodes L q).biUnion G = (ct.prune L q).nodes.biUnion G := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨m, hm, hxm⟩, hxs⟩
    rw [← nodes_prune_union ct q, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact ⟨m, hm, hxm⟩
    · exact (hxs ⟨m, hm, hxm⟩).elim
  · rintro ⟨m, hm, hxm⟩
    have hmn : m ∈ ct.nodes := by
      rw [← nodes_prune_union ct q]; exact Finset.mem_union_left _ hm
    refine ⟨⟨m, hmn, hxm⟩, ?_⟩
    rintro ⟨a, ha, hxa⟩
    have han : a ∈ ct.nodes := by
      rw [← nodes_prune_union ct q]; exact Finset.mem_union_right _ ha
    have hma := fragment_node hfrag (Finset.mem_union_left _ hmn)
    have e := ruleMatches_unique H (fragment_node hfrag (Finset.mem_union_left _ han)) hma
      (hG _ hxa) (hG _ hxm)
    subst e
    obtain ⟨a₀, ha₀, eq, hp⟩ := subNodes_path hfrag ha
    exact prune_no_inspector H hfrag hm (path_root ha₀) hp eq

/-- **Lemma 3, grow.** -/
private theorem inv2_grow (hS : RewriteSystem P ar L R) {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar)
    {σ : Conf2 F ι} (hI : Inv2 P ar L R t₀ σ) {c : Config F} (hc : c ∈ σ.ct.buds) :
    Inv2 P ar L R t₀ { σ with
      redsL := σ.redsL ∪ matchesL ar L R σ.term c
      am := σ.am ∪ matchesNL ar L R σ.term c
      ct := σ.ct.grow P ar (lhss R) L σ.term c } := by
  obtain ⟨hR, hL, hne, hw⟩ := hS
  obtain ⟨hsteps, hfrag, hredsL, hpre, hd1, hd2, hd3, hen, hdis⟩ := hI
  have H := hyp_of hR hL hne hw (steps_ground hw h0 hsteps)
  obtain ⟨hf', hn'⟩ := grow_fragment H hfrag hc
  have hcn := fragment_node hfrag (Finset.mem_union_right _ hc)
  have hcN : c ∉ σ.ct.nodes := Finset.disjoint_left.1 (buds_disjoint_nodes H hfrag) hc
  have hfresh : Disjoint (matchesNL ar L R σ.term c)
      (σ.ct.nodes.biUnion (matchesNL ar L R σ.term)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨n, hn, hxn⟩ := Finset.mem_biUnion.1 hx'
    have e := ruleMatches_unique H hcn (fragment_node hfrag (Finset.mem_union_left _ hn))
      (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hxn).1
    exact hcN (e ▸ hn)
  refine ⟨hsteps, hf', ?_, ?_, ?_, ?_, hd3, hen, hdis⟩
  · dsimp only
    rw [hn', Finset.biUnion_insert, hredsL, Finset.union_comm]
  · dsimp only
    rw [hn', Finset.biUnion_insert, ← hpre]
    ext x; simp only [Finset.mem_union]; tauto
  · refine Finset.disjoint_union_left.2 ⟨hd1, hfresh.mono_right ?_⟩
    rw [← hpre]; intro x hx; simp [hx]
  · refine Finset.disjoint_union_left.2 ⟨hd2, hfresh.mono_right ?_⟩
    rw [← hpre]; intro x hx; simp [hx]

/-- **Lemma 3, check.** -/
private theorem inv2_check {t₀ : Pat F} {σ : Conf2 F ι} (hI : Inv2 P ar L R t₀ σ)
    {r : RuleAt ι} (hr : r ∈ σ.am) :
    Inv2 P ar L R t₀ (if sideCheck R σ.term r then { σ with am := σ.am.erase r, en := insert r σ.en }
        else { σ with am := σ.am.erase r, dis := insert r σ.dis }) := by
  obtain ⟨hsteps, hfrag, hredsL, hpre, hd1, hd2, hd3, hen, hdis⟩ := hI
  have hrd : r ∉ σ.dis := Finset.disjoint_left.1 hd1 hr
  have hre : r ∉ σ.en := Finset.disjoint_left.1 hd2 hr
  split_ifs with hc
  · refine ⟨hsteps, hfrag, hredsL, ?_, hd1.mono_left (Finset.erase_subset _ _), ?_, ?_, ?_, hdis⟩
    · dsimp only
      rw [← hpre]
      ext x
      by_cases e : x = r
      · subst e; simp [hr]
      · simp [e]
    · exact Finset.disjoint_insert_right.2 ⟨by simp, hd2.mono_left (Finset.erase_subset _ _)⟩
    · exact Finset.disjoint_insert_right.2 ⟨hrd, hd3⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact sideCheck_iff.1 hc
      · exact hen x hx
  · refine ⟨hsteps, hfrag, hredsL, ?_, ?_, hd2.mono_left (Finset.erase_subset _ _), ?_, hen, ?_⟩
    · dsimp only
      rw [← hpre]
      ext x
      by_cases e : x = r
      · subst e; simp [hr]
      · simp [e]
    · exact Finset.disjoint_insert_right.2 ⟨by simp, hd1.mono_left (Finset.erase_subset _ _)⟩
    · exact Finset.disjoint_insert_left.2 ⟨hre, hd3⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · intro u hu hcu
        exact hc (sideCheck_iff.2 ⟨u, hu, hcu⟩)
      · exact hdis x hx

/-- A redex of Algorithm 2 (a linear redex or an enabled pre-match) is a match of a node, at a
subterm that passes the check. -/
private theorem redex2 (hS : RewriteSystem P ar L R) {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar)
    {σ : Conf2 F ι} (hI : Inv2 P ar L R t₀ σ) {r : RuleAt ι} (hr : r ∈ σ.redsL ∪ σ.en) :
    ∃ n ∈ σ.ct.nodes, r ∈ ruleMatches ar L R σ.term n ∧ ∃ u, σ.term.at r.pos = some u ∧ u.WF ar ∧
      (R r.rule).lhs.toPat.Matches u [] ∧ Consistent (R r.rule).lhs u ∧ (R r.rule).holds u = true := by
  obtain ⟨hR, hL, hne, hw⟩ := hS
  obtain ⟨hsteps, hfrag, hredsL, hpre, hd1, hd2, hd3, hen, hdis⟩ := hI
  have hg := steps_ground hw h0 hsteps
  have H := hyp_of hR hL hne hw hg
  obtain ⟨n, hn, hrn⟩ : ∃ n ∈ σ.ct.nodes, r ∈ ruleMatches ar L R σ.term n := by
    rcases Finset.mem_union.1 hr with h | h
    · rw [hredsL, Finset.mem_biUnion] at h
      obtain ⟨n, hn, h⟩ := h
      exact ⟨n, hn, (Finset.mem_filter.1 h).1⟩
    · have h' : r ∈ σ.am ∪ σ.dis ∪ σ.en := Finset.mem_union_right _ h
      rw [hpre, Finset.mem_biUnion] at h'
      obtain ⟨n, hn, h'⟩ := h'
      exact ⟨n, hn, (Finset.mem_filter.1 h').1⟩
  have hnn := fragment_node hfrag (Finset.mem_union_left _ hn)
  obtain ⟨hdom, hmatch⟩ := ruleMatches_sound H hnn hrn
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((Pat.mem_dom_iff _ _).1 hdom)
  refine ⟨n, hn, hrn, u, hu, Pat.at_wf _ _ _ hg.2 hu, (matches_at_iff hu).1 hmatch, ?_⟩
  rcases Finset.mem_union.1 hr with h | h
  · rw [hredsL, Finset.mem_biUnion] at h
    obtain ⟨m, -, h⟩ := h
    have hg' : (R r.rule).guarded = false := by simpa using (Finset.mem_filter.1 h).2
    obtain ⟨hlin, hcond⟩ := unguarded hg'
    exact ⟨consistent_of_linear hlin u, by simp [Rule.holds, hcond]⟩
  · obtain ⟨u', hu', hc, hh⟩ := hen r h
    rw [hu] at hu'
    cases hu'
    exact ⟨hc, hh⟩

/-- A redex of Algorithm 2 is a rewrite step. -/
private theorem redex2_step (hS : RewriteSystem P ar L R) {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar)
    {σ : Conf2 F ι} (hI : Inv2 P ar L R t₀ σ) {r : RuleAt ι} (hr : r ∈ σ.redsL ∪ σ.en) :
    Step R σ.term (contract R σ.term r.rule r.pos) := by
  obtain ⟨-, -, -, u, hu, huw, hpre, hc, hh⟩ := redex2 hS h0 hI hr
  exact ⟨r.rule, r.pos, rewritesAt_contract (hS.2.2.2 r.rule) hu huw hpre hc hh⟩

/-- **Lemma 3, rewrite**, with `Update`. -/
private theorem inv2_rewrite (hS : RewriteSystem P ar L R) {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar)
    {σ : Conf2 F ι} (hI : Inv2 P ar L R t₀ σ) {r : RuleAt ι} (hr : r ∈ σ.redsL ∪ σ.en) :
    Inv2 P ar L R t₀ (rewrite2 ar L R σ r) := by
  have hstep := redex2_step hS h0 hI hr
  obtain ⟨n, hn, hrn, u, hu, huw, hmatch, hc, hh⟩ := redex2 hS h0 hI hr
  obtain ⟨hR, hL, hne, hw⟩ := hS
  obtain ⟨t, redsL, am, dis, en, ct⟩ := σ
  obtain ⟨hsteps, hfrag, hredsL, hpre, hd1, hd2, hd3, hen, hdis⟩ := hI
  dsimp only at *
  have hg := steps_ground hw h0 hsteps
  have H := hyp_of hR hL hne hw hg
  have hnn := fragment_node hfrag (Finset.mem_union_left _ hn)
  have hdom : r.pos ∈ t.dom := (ruleMatches_sound H hnn hrn).1
  obtain ⟨v, hvw, hcon⟩ := contract_replace (hw r.rule) hu huw hmatch hc
  have hagree : ∀ m ∈ (ct.prune L r.pos).nodes,
      headAt (contract R t r.rule r.pos) (m.pos ++ L m.state) = headAt t (m.pos ++ L m.state) := by
    intro m hm
    rw [hcon]
    exact headAt_replace_of_not_prefix (prune_not_below H hfrag hdom hm)
  have hsdL := sdiff_subNodes H hfrag (G := matchesL ar L R t) (fun _ => Finset.filter_subset _ _) r.pos
  have hsdNL := sdiff_subNodes H hfrag (G := matchesNL ar L R t)
    (fun _ => Finset.filter_subset _ _) r.pos
  have hL' : (ct.prune L r.pos).nodes.biUnion (matchesL ar L R (contract R t r.rule r.pos)) =
      (ct.prune L r.pos).nodes.biUnion (matchesL ar L R t) :=
    Finset.biUnion_congr rfl fun m hm => by unfold matchesL; rw [ruleMatches_congr (hagree m hm)]
  have hNL' : (ct.prune L r.pos).nodes.biUnion (matchesNL ar L R (contract R t r.rule r.pos)) =
      (ct.prune L r.pos).nodes.biUnion (matchesNL ar L R t) :=
    Finset.biUnion_congr rfl fun m hm => by unfold matchesNL; rw [ruleMatches_congr (hagree m hm)]
  -- a surviving pre-match keeps its check, unless a sensitive position lies above `r.pos`
  have hstable : ∀ x, x ∈ am ∪ dis ∪ en →
      x ∉ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t) →
      (¬ ∃ q' ∈ sensitive (R x.rule), x.pos ++ q' <+: r.pos) →
      ((∃ w, (contract R t r.rule r.pos).at x.pos = some w ∧ Consistent (R x.rule).lhs w ∧
          (R x.rule).holds w = true) ↔
        (∃ w, t.at x.pos = some w ∧ Consistent (R x.rule).lhs w ∧ (R x.rule).holds w = true)) := by
    intro x hx hxg hs
    have hx' : x ∈ ct.nodes.biUnion (matchesNL ar L R t) \
        (ct.subNodes L r.pos).biUnion (matchesNL ar L R t) := Finset.mem_sdiff.2 ⟨hpre ▸ hx, hxg⟩
    rw [hsdNL, Finset.mem_biUnion] at hx'
    obtain ⟨m, hm, hxm⟩ := hx'
    have hxm := (Finset.mem_filter.1 hxm).1
    have hmN : m ∈ ct.nodes := by
      rw [← nodes_prune_union ct r.pos]; exact Finset.mem_union_left _ hm
    have hmn := fragment_node hfrag (Finset.mem_union_left _ hmN)
    have hxpre := (ruleMatches_sound H hmn hxm).2
    rw [hcon]
    refine check_stable (hw x.rule) hg.2 hdom hvw hxpre ?_ ?_ hs
    · intro hle
      exact prune_not_below H hfrag hdom hm (hle.trans (ruleMatches_below H hmn hxm))
    · intro r' l' hr' hne' e
      obtain ⟨a, ha, ea, hp⟩ := ruleMatches_tracking H hmn hxm hr' hne'
      exact prune_no_inspector H hfrag hm (path_root ha) hp (ea.trans e)
  have hrem : ∀ (X : Finset (RuleAt ι)) x, x ∈ remAt R X r.pos ↔
      x ∈ X ∧ ∃ q' ∈ sensitive (R x.rule), x.pos ++ q' <+: r.pos := by
    intro X x; simp [remAt]
  refine ⟨hsteps.tail hstep, prune_fragment hfrag hagree, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rewrite2]
    rw [hL', ← hsdL, hredsL]
  · simp only [rewrite2]
    rw [hNL', ← hsdNL, ← hpre]
    ext x
    have hsub : x ∈ remAt R ((en \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t)) ∪
        (dis \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t))) r.pos →
        x ∈ (en \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t)) ∪
          (dis \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t)) :=
      fun h => Finset.mem_of_mem_filter _ h
    generalize remAt R ((en \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t)) ∪
        (dis \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t))) r.pos = rem at hsub ⊢
    generalize (ct.subNodes L r.pos).biUnion (matchesNL ar L R t) = g at hsub ⊢
    simp only [Finset.mem_union, Finset.mem_sdiff] at hsub ⊢
    tauto
  · simp only [rewrite2]
    rw [Finset.disjoint_left]
    intro x
    have := fun h => Finset.disjoint_left.1 hd1 (show x ∈ am from h)
    generalize remAt R ((en \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t)) ∪
        (dis \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t))) r.pos = rem
    generalize (ct.subNodes L r.pos).biUnion (matchesNL ar L R t) = g
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  · simp only [rewrite2]
    rw [Finset.disjoint_left]
    intro x
    have := fun h => Finset.disjoint_left.1 hd2 (show x ∈ am from h)
    generalize remAt R ((en \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t)) ∪
        (dis \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t))) r.pos = rem
    generalize (ct.subNodes L r.pos).biUnion (matchesNL ar L R t) = g
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  · simp only [rewrite2]
    rw [Finset.disjoint_left]
    intro x
    have := fun h => Finset.disjoint_left.1 hd3 (show x ∈ dis from h)
    generalize remAt R ((en \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t)) ∪
        (dis \ (ct.subNodes L r.pos).biUnion (matchesNL ar L R t))) r.pos = rem
    generalize (ct.subNodes L r.pos).biUnion (matchesNL ar L R t) = g
    simp only [Finset.mem_sdiff]
    tauto
  · simp only [rewrite2]
    intro x hx
    simp only [Finset.mem_sdiff] at hx
    obtain ⟨⟨hxe, hxg⟩, hxr⟩ := hx
    rw [hrem] at hxr
    have hs : ¬ ∃ q' ∈ sensitive (R x.rule), x.pos ++ q' <+: r.pos := fun h =>
      hxr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxe, hxg⟩), h⟩
    exact (hstable x (Finset.mem_union_right _ hxe) hxg hs).2 (hen x hxe)
  · simp only [rewrite2]
    intro x hx w hw hcw
    simp only [Finset.mem_sdiff] at hx
    obtain ⟨⟨hxd, hxg⟩, hxr⟩ := hx
    rw [hrem] at hxr
    have hs : ¬ ∃ q' ∈ sensitive (R x.rule), x.pos ++ q' <+: r.pos := fun h =>
      hxr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hxd, hxg⟩), h⟩
    obtain ⟨w', hw', hc'⟩ :=
      (hstable x (Finset.mem_union_left _ (Finset.mem_union_right _ hxd)) hxg hs).1 ⟨w, hw, hcw⟩
    exact hdis x hxd w' hw' hc'

/-- **Lemma 3, maintenance.** -/
private theorem inv2_step (hS : RewriteSystem P ar L R) {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar)
    {σ σ' : Conf2 F ι} (hI : Inv2 P ar L R t₀ σ) (hs : Step2 P ar L R σ σ') :
    Inv2 P ar L R t₀ σ' := by
  cases hs with
  | grow hc => exact inv2_grow hS h0 hI hc
  | check hr => exact inv2_check hI hr
  | rewrite hr => exact inv2_rewrite hS h0 hI hr

/-- **Lemma 3**, with conditions. -/
public theorem nonLinearInvariant : NonLinearInvariant P ar L R := by
  intro hS t₀ hc hw
  refine ⟨⟨.refl, FragmentAt.bud _ _, rfl, rfl, by simp [init2], by simp [init2], by simp [init2],
    by simp [init2], by simp [init2]⟩, fun σ σ' hI hs => inv2_step hS ⟨hc, hw⟩ hI hs⟩

/-- One iteration of the loop of `normalizeNonLinear`, after the test. -/
private def body2 (select : CT F → Finset (RuleAt ι) → Finset (RuleAt ι) → Action F ι)
    (σ : Conf2 F ι) : Conf2 F ι :=
  match select σ.ct σ.am (σ.redsL ∪ σ.en) with
  | .grow c => { σ with
      redsL := σ.redsL ∪ matchesL ar L R σ.term c
      am := σ.am ∪ matchesNL ar L R σ.term c
      ct := σ.ct.grow P ar (lhss R) L σ.term c }
  | .check r =>
    if sideCheck R σ.term r then { σ with am := σ.am.erase r, en := insert r σ.en }
    else { σ with am := σ.am.erase r, dis := insert r σ.dis }
  | .rewrite r => rewrite2 ar L R σ r

/-- The loop of `normalizeNonLinear`, from the configuration `σ`. -/
private def run2 (select : CT F → Finset (RuleAt ι) → Finset (RuleAt ι) → Action F ι) :
    ℕ → Conf2 F ι → Option (Pat F)
  | 0, _ => none
  | k + 1, σ =>
    if σ.ct.buds = ∅ ∧ σ.redsL = ∅ ∧ σ.en = ∅ ∧ σ.am = ∅ then some σ.term
    else run2 select k (body2 (P := P) (ar := ar) (L := L) (R := R) select σ)

/-- `normalizeNonLinear` is `run2` from the initial configuration. -/
private theorem normalizeNonLinear_eq
    (select : CT F → Finset (RuleAt ι) → Finset (RuleAt ι) → Action F ι) (fuel : ℕ)
    (t₀ : Pat F) :
    normalizeNonLinear P ar L R select fuel t₀ =
      run2 (P := P) (ar := ar) (L := L) (R := R) select fuel (init2 R t₀) := by
  unfold normalizeNonLinear init2
  simp only [Id.run]
  conv_rhs => rw [← List.length_range (n := fuel)]
  generalize List.range fuel = xs
  generalize hs : ((none : Option (Option (Pat F))), t₀, (∅ : Finset (RuleAt ι)),
    (∅ : Finset (RuleAt ι)), (∅ : Finset (RuleAt ι)), (∅ : Finset (RuleAt ι)),
    CT.bud (initial (lhss R)) []) = s0
  have e : (⟨t₀, ∅, ∅, ∅, ∅, .bud (initial (lhss R)) []⟩ : Conf2 F ι) =
      ⟨s0.2.1, s0.2.2.1, s0.2.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1, s0.2.2.2.2.2.2⟩ := by
    subst hs; rfl
  have h1 : s0.1 = none := by subst hs; rfl
  rw [e]
  clear hs e
  obtain ⟨o, t, redsL, am, dis, en, ct⟩ := s0
  subst h1
  induction xs generalizing t redsL am dis en ct with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.length_cons, run2]
    by_cases hf : ct.buds = ∅ ∧ redsL = ∅ ∧ en = ∅ ∧ am = ∅
    · simp [hf]; rfl
    · simp only [hf, ite_false]
      cases h : select ct am (redsL ∪ en) with
      | grow c => simp [body2, h, ih]
      | rewrite r => simp [body2, rewrite2, h, ih]
      | check r => by_cases hc : sideCheck R t r <;> simp [body2, h, hc, ih]

/-- With a valid strategy, an iteration on a configuration that is not final is a step. -/
private theorem body2_step
    {select : CT F → Finset (RuleAt ι) → Finset (RuleAt ι) → Action F ι}
    (hv : ValidSelect2 select) {σ : Conf2 F ι}
    (hσ : ¬ (σ.ct.buds = ∅ ∧ σ.redsL = ∅ ∧ σ.en = ∅ ∧ σ.am = ∅)) :
    Step2 P ar L R σ (body2 (P := P) (ar := ar) (L := L) (R := R) select σ) := by
  have hne : σ.ct.buds.Nonempty ∨ σ.am.Nonempty ∨ (σ.redsL ∪ σ.en).Nonempty := by
    by_contra hc
    simp only [not_or, Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hc
    exact hσ ⟨hc.1, hc.2.2.1, hc.2.2.2, hc.2.1⟩
  rcases hv σ.ct σ.am (σ.redsL ∪ σ.en) hne with ⟨c, hc, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩
  · unfold body2; rw [e]; exact Step2.grow hc
  · unfold body2; rw [e]; exact Step2.check hr
  · unfold body2; rw [e]; exact Step2.rewrite hr

/-- The loop of Algorithm 2 only returns from a configuration that satisfies the invariant and is
final. -/
private theorem run2_final (hS : RewriteSystem P ar L R)
    {select : CT F → Finset (RuleAt ι) → Finset (RuleAt ι) → Action F ι}
    (hv : ValidSelect2 select) {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar) :
    ∀ k (σ : Conf2 F ι) t, Inv2 P ar L R t₀ σ →
      run2 (P := P) (ar := ar) (L := L) (R := R) select k σ = some t →
      ∃ σ', Inv2 P ar L R t₀ σ' ∧ σ'.ct.buds = ∅ ∧ σ'.redsL = ∅ ∧ σ'.en = ∅ ∧ σ'.am = ∅ ∧
        σ'.term = t := by
  intro k
  induction k with
  | zero => intro σ t _ h; simp [run2] at h
  | succ k ih =>
    intro σ t hI h
    simp only [run2] at h
    split at h
    · rename_i hf
      exact ⟨σ, hI, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, Option.some.inj h⟩
    · rename_i hf
      exact ih _ t (inv2_step hS h0 hI (body2_step hv hf)) h

/-- **Corollary 2**, with conditions. -/
public theorem nonLinearCorrect : NonLinearCorrect P ar L R := by
  intro hS select hv t₀ hc hw fuel t h
  rw [normalizeNonLinear_eq] at h
  obtain ⟨σ, ⟨hsteps, hfrag, hredsL, hpre, -, -, -, -, hdis⟩, hb, hrl, hen, ham, rfl⟩ :=
    run2_final hS hv ⟨hc, hw⟩ fuel _ t (nonLinearInvariant hS t₀ hc hw).1 h
  obtain ⟨hR, hL, hne, hwr⟩ := hS
  have hg := steps_ground hwr ⟨hc, hw⟩ hsteps
  have H := hyp_of hR hL hne hwr hg
  refine ⟨hsteps, normal_of_complete hwr hg fun i q hq hm => ?_⟩
  obtain ⟨n, hn, hin⟩ := ruleMatches_complete H hq hm
  have hnN := fragment_complete H hfrag hb hn
  cases hgd : (R i).guarded
  · have : ⟨i, q⟩ ∈ σ.redsL :=
      hredsL ▸ Finset.mem_biUnion.2 ⟨n, hnN, Finset.mem_filter.2 ⟨hin, by simp [hgd]⟩⟩
    rw [hrl] at this
    simp at this
  · have : ⟨i, q⟩ ∈ σ.am ∪ σ.dis ∪ σ.en :=
      hpre ▸ Finset.mem_biUnion.2 ⟨n, hnN, Finset.mem_filter.2 ⟨hin, hgd⟩⟩
    rw [ham, hen] at this
    simp only [Finset.empty_union, Finset.union_empty] at this
    rintro ⟨u, hu, hcu, hh⟩
    exact hdis _ this u hu ⟨hcu, hh⟩

/-- From a configuration satisfying the invariant whose term has no infinite rewrite sequence, the
loop of Algorithm 2 ends: lexicographically, a rewrite is a step of the term, a grow step adds a
node of the evaluation tree, and a check step removes an ambiguous pre-match. -/
private theorem run2_terminates (hS : RewriteSystem P ar L R)
    {select : CT F → Finset (RuleAt ι) → Finset (RuleAt ι) → Action F ι}
    (hv : ValidSelect2 select) {t₀ : Pat F} (h0 : t₀.Closed ∧ t₀.WF ar) :
    ∀ t, Acc (fun a b => Step R b a) t → ∀ (m k : ℕ) (σ : Conf2 F ι), σ.term = t →
      Inv2 P ar L R t₀ σ → missing P ar L R t σ.ct = m → σ.am.card = k →
      ∃ fuel, (run2 (P := P) (ar := ar) (L := L) (R := R) select fuel σ).isSome := by
  intro t ht
  induction ht with
  | intro t _ ih =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro σ hσt hI hm hk
        by_cases hf : σ.ct.buds = ∅ ∧ σ.redsL = ∅ ∧ σ.en = ∅ ∧ σ.am = ∅
        · exact ⟨1, by simp [run2, hf]⟩
        · suffices h : ∃ fuel, (run2 (P := P) (ar := ar) (L := L) (R := R) select fuel
              (body2 (P := P) (ar := ar) (L := L) (R := R) select σ)).isSome by
            obtain ⟨fuel, hfuel⟩ := h
            exact ⟨fuel + 1, by simp only [run2, hf, ite_false]; exact hfuel⟩
          have hs := body2_step (P := P) (ar := ar) (L := L) (R := R) hv hf
          have hI' := inv2_step hS h0 hI hs
          generalize body2 (P := P) (ar := ar) (L := L) (R := R) select σ = σ' at hs hI'
          cases hs with
          | grow hc =>
            subst hσt
            obtain ⟨hR, hL, hne, hw⟩ := hS
            have H := hyp_of hR hL hne hw (steps_ground hw h0 hI.1)
            exact ihm _ (hm ▸ grow_missing H hI.2.1 hc) _ _ rfl hI' rfl rfl
          | check hr =>
            split_ifs at hI' ⊢
            · exact ihk _ (hk ▸ Finset.card_erase_lt_of_mem hr) _ hσt hI' hm rfl
            · exact ihk _ (hk ▸ Finset.card_erase_lt_of_mem hr) _ hσt hI' hm rfl
          | rewrite hr =>
            subst hσt
            exact ih _ (redex2_step hS h0 hI hr) _ _ _ rfl hI' rfl rfl

/-- **Termination of Algorithm 2.** -/
public theorem nonLinearTerminates : NonLinearTerminates P ar L R := by
  intro hS select hv t₀ hc hw hacc
  obtain ⟨k, hk⟩ := run2_terminates hS hv ⟨hc, hw⟩ t₀ hacc _ _ (init2 R t₀) rfl
    (nonLinearInvariant hS t₀ hc hw).1 rfl rfl
  exact ⟨k, by rw [normalizeNonLinear_eq]; exact hk⟩

end MercLib.Sabre
