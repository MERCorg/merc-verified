module

public import MercLib.Theory.Cleave.Cleave

@[expose] public section

/-!
# Proofs: decomposing linear processes (cleave)

`invariantCleaveValid` (Theorem 5.3 of [Laveaux2021b]), `cleaveValid` (Theorem 4.8) and
`cleaveWithoutCoverUnsound`.

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorems are
stated in `Challenges/Cleave.lean` (human-vetted); the definitions live in
`MercLib/Theory/Cleave/Cleave.lean`.
-/

namespace MercLib.Cleave

open Cslib
open scoped Classical

variable {N I : Type} {D : N → Type} {E : I → Type} {Act H Λ : Type}

/-! ## Projections -/

private theorem proj_eq_iff {U : Set N} {d d' : (j : N) → D j} :
    proj U d = proj U d' ↔ ∀ j ∈ U, d j = d' j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j, hj⟩
  · intro h
    funext j
    exact h j.1 j.2

/-! ## The communication function -/

private theorem filterMap_singleton' {α β : Type} (f : α → Option β) (a : α) :
    Multiset.filterMap f {a} = ((f a).map singleton).getD 0 := by
  rw [← Multiset.cons_zero, Multiset.filterMap_cons]
  simp

private theorem filterMap_none' {α β : Type} (s : Multiset α) :
    Multiset.filterMap (fun _ => (none : Option β)) s = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => rw [Multiset.filterMap_cons_none a s rfl, ih]

private theorem filterMap_acts (s : Side) (α : Multiset Act) :
    (α.map (Atom.act (I := I) (H := H))).filterMap (Atom.syncData s) = 0 := by
  simp [Multiset.filterMap_map, Function.comp_def, Atom.syncData, filterMap_none']

private theorem inter_singleton {α : Type} [DecidableEq α] (a b : α) :
    ({a} : Multiset α) ∩ {b} = if a = b then {a} else 0 := by
  split_ifs with h
  · subst h
    exact le_antisymm Multiset.inter_le_left (Multiset.le_inter le_rfl le_rfl)
  · rw [Multiset.inter_eq_zero_iff_disjoint]
    simpa [eq_comm] using h

private theorem gamma_eq_self {ω : Multiset (Atom Act I H)}
    (h : ω.filterMap (Atom.syncData .left) = 0 ∨ ω.filterMap (Atom.syncData .right) = 0) :
    gamma ω = ω := by
  rcases h with h | h <;> simp [gamma, h]

/-- The atoms of an independent step: no synchronisation. -/
private theorem gamma_indep (α : Multiset Act) :
    gamma ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.tag}) = α.map Atom.act + {Atom.tag} :=
  gamma_eq_self (Or.inl (by simp [filterMap_acts, filterMap_singleton', Atom.syncData]))

private theorem gamma_pair (α β : Multiset Act) (i i' : I) (h h' : H) :
    gamma ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.syncOf .left i h} +
        (β.map Atom.act + {Atom.syncOf .right i' h'})) =
      if (i, h) = (i', h') then α.map Atom.act + β.map Atom.act + {Atom.sync i h}
      else α.map Atom.act + {Atom.syncOf .left i h} +
        (β.map Atom.act + {Atom.syncOf .right i' h'}) := by
  have hl : ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.syncOf .left i h} +
      (β.map Atom.act + {Atom.syncOf .right i' h'})).filterMap (Atom.syncData .left) =
      {(i, h)} := by
    simp [filterMap_acts, filterMap_singleton', Atom.syncData]
  have hr : ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.syncOf .left i h} +
      (β.map Atom.act + {Atom.syncOf .right i' h'})).filterMap (Atom.syncData .right) =
      {(i', h')} := by
    simp [filterMap_acts, filterMap_singleton', Atom.syncData]
  simp only [gamma, hl, hr, inter_singleton]
  split_ifs with hp
  · simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [Multiset.map_singleton]
    have : (α.map Atom.act : Multiset (Atom Act I H)) + {Atom.syncOf .left i h} +
        (β.map Atom.act + {Atom.syncOf .right i h}) =
        α.map Atom.act + β.map Atom.act + {Atom.syncOf .right i h} + {Atom.syncOf .left i h} := by
      ac_rfl
    rw [this, add_tsub_cancel_right, add_tsub_cancel_right]
  · simp only [Multiset.map_zero, tsub_zero, add_zero]

/-- Matching synchronisation atoms of the two sides with different data do not communicate. -/
private theorem gamma_dep_left (α β : Multiset Act) (i : I) (h : H) :
    gamma ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.syncOf .left i h} +
        (β.map Atom.act + {Atom.tag})) =
      α.map Atom.act + {Atom.syncOf .left i h} + (β.map Atom.act + {Atom.tag}) :=
  gamma_eq_self (Or.inr (by simp [filterMap_acts, filterMap_singleton', Atom.syncData]))

private theorem gamma_dep_right (α β : Multiset Act) (i : I) (h : H) :
    gamma ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.tag} +
        (β.map Atom.act + {Atom.syncOf .right i h})) =
      α.map Atom.act + {Atom.tag} + (β.map Atom.act + {Atom.syncOf .right i h}) :=
  gamma_eq_self (Or.inl (by simp [filterMap_acts, filterMap_singleton', Atom.syncData]))

private theorem gamma_single (α : Multiset Act) (s : Side) (i : I) (h : H) :
    gamma ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.syncOf s i h}) =
      α.map Atom.act + {Atom.syncOf s i h} := by
  cases s
  · exact gamma_eq_self (Or.inr (by simp [filterMap_acts, filterMap_singleton', Atom.syncData]))
  · exact gamma_eq_self (Or.inl (by simp [filterMap_acts, filterMap_singleton', Atom.syncData]))

private theorem gamma_two_tags (α β : Multiset Act) :
    gamma ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.tag} + (β.map Atom.act + {Atom.tag})) =
      α.map Atom.act + {Atom.tag} + (β.map Atom.act + {Atom.tag}) :=
  gamma_eq_self (Or.inl (by simp [filterMap_acts, filterMap_singleton', Atom.syncData]))

/-! ## The allowed multi-actions -/

/-- An allowed multi-action has no `sync^V` or `sync^W` atom. -/
private theorem allowed_not_syncOf {P : Lpe N I D E Act} {lab : Act → Λ} {K : Set I}
    {ω : Multiset (Atom Act I H)} (hA : allowed P lab K ω) (s : Side) (i : I) (h : H) :
    Atom.syncOf s i h ∉ ω := by
  intro hm
  have hl : Label.syncOf s i ∈ ω.map (Atom.label lab) :=
    Multiset.mem_map_of_mem (Atom.label lab) hm
  obtain ⟨i', d, e, h1 | ⟨_, h1⟩⟩ := hA <;> rw [h1] at hl <;> simp at hl

/-- An allowed multi-action has at most one `tag`. -/
private theorem allowed_not_two_tags {P : Lpe N I D E Act} {lab : Act → Λ} {K : Set I}
    (α β : Multiset Act)
    (hA : allowed P lab K ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.tag} +
      (β.map Atom.act + {Atom.tag}))) : False := by
  obtain ⟨i', d, e, h1 | ⟨_, h1⟩⟩ := hA
  · have := congrArg (Multiset.count Label.tag) h1
    simp [Multiset.map_add, Atom.label, Multiset.map_map, Function.comp_def] at this
  · have := congrArg (Multiset.count Label.tag) h1
    simp [Multiset.map_add, Atom.label, Multiset.map_map, Function.comp_def] at this

/-- The labels of the actions of `α` as a multi-action of the composition. -/
private theorem map_label_acts (lab : Act → Λ) (α : Multiset Act) :
    (α.map Atom.act : Multiset (Atom Act I H)).map (Atom.label lab) =
      α.map (fun a => Label.act (lab a)) := by
  simp [Multiset.map_map, Function.comp_def, Atom.label]

private theorem filter_acts (p : Atom Act I H → Prop) [DecidablePred p] (hp : ∀ a, p (Atom.act a))
    (α : Multiset Act) : (α.map Atom.act).filter p = α.map Atom.act :=
  Multiset.filter_eq_self.mpr (by simp [hp])

private theorem filter_sync_indep (α : Multiset Act) :
    ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.tag}).filter (fun a => a.isSync = false) =
      α.map Atom.act + {Atom.tag} := by
  rw [Multiset.filter_add, Multiset.filter_singleton, filter_acts _ (fun _ => rfl)]
  rfl

private theorem filter_tag_indep (α : Multiset Act) :
    ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.tag}).filter (fun a => a.isTag = false) =
      α.map Atom.act := by
  rw [Multiset.filter_add, Multiset.filter_singleton, filter_acts _ (fun _ => rfl)]
  simp [Atom.isTag]

private theorem filter_sync_pair (α β : Multiset Act) (i : I) (h : H) :
    ((α.map Atom.act : Multiset (Atom Act I H)) + β.map Atom.act + {Atom.sync i h}).filter
      (fun a => a.isSync = false) = α.map Atom.act + β.map Atom.act := by
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_singleton,
    filter_acts _ (fun _ => rfl), filter_acts _ (fun _ => rfl)]
  simp [Atom.isSync]

private theorem filter_tag_acts (α : Multiset Act) :
    (α.map Atom.act : Multiset (Atom Act I H)).filter (fun a => a.isTag = false) =
      α.map Atom.act :=
  filter_acts _ (fun _ => rfl) α

/-- A multi-action with a `sync^s` atom is not allowed after hiding the `sync` atoms. -/
private theorem not_allowed_syncOf {P : Lpe N I D E Act} {lab : Act → Λ} {K : Set I}
    {ω : Multiset (Atom Act I H)} {s : Side} {i : I} {h : H} (hm : Atom.syncOf s i h ∈ ω)
    (hA : allowed P lab K (ω.filter (fun a => a.isSync = false))) : False :=
  allowed_not_syncOf hA s i h (Multiset.mem_filter.mpr ⟨hm, rfl⟩)

/-- The label of an independent step. -/
private theorem allowed_indep {P : Lpe N I D E Act} {lab : Act → Λ} {K : Set I} {r : I}
    (hr : r ∈ K) (d : (j : N) → D j) (e : E r) :
    allowed (H := H) P lab K ((P.act r d e).map Atom.act + {Atom.tag}) :=
  ⟨r, d, e, Or.inr ⟨hr, by rw [Multiset.map_add, map_label_acts]; rfl⟩⟩

private theorem gamma_pair_eq (α β : Multiset Act) (i : I) (h : H) :
    gamma ((α.map Atom.act : Multiset (Atom Act I H)) + {Atom.syncOf .left i h} +
        (β.map Atom.act + {Atom.syncOf .right i h})) =
      α.map Atom.act + β.map Atom.act + {Atom.sync i h} := by
  rw [gamma_pair]
  simp

/-! ## Unfolding the composition -/

private theorem composition_tr_iff {P : Lpe N I D E Act} {lab : Act → Λ}
    {tV tW : SeparationTuple P H} {s s' : ((j : tV.U) → D j) × ((j : tW.U) → D j)}
    {ω : Multiset (Atom Act I H)} :
    (composition P lab tV tW).Tr s ω s' ↔
      ∃ ω₀, (par (tV.lts .left) (tW.lts .right)).Tr s ω₀ s' ∧
        allowed P lab (tV.K ∪ tW.K) ((gamma ω₀).filter (fun a => a.isSync = false)) ∧
        ω = ((gamma ω₀).filter (fun a => a.isSync = false)).filter (fun a => a.isTag = false) := by
  simp only [composition, hide, allow, comm]
  constructor
  · rintro ⟨_, ⟨⟨_, ⟨ω₀, hp, rfl⟩, rfl⟩, hA⟩, rfl⟩
    exact ⟨ω₀, hp, hA, rfl⟩
  · rintro ⟨ω₀, hp, hA, rfl⟩
    exact ⟨_, ⟨⟨_, ⟨ω₀, hp, rfl⟩, rfl⟩, hA⟩, rfl⟩

/-! ## Theorem 5.3 -/

/-- The bisimulation of Theorems 4.8 and 5.3: `IsCleave` with requirement ORI only where `ψ`
holds, which is what the components restricted by `ψ` satisfy. -/
private theorem core (P : Lpe N I D E Act) (lab : Act → Λ) (tV tW : SeparationTuple P H)
    (ψ : ((j : N) → D j) → Prop) (hcov : tV.U ∪ tW.U = Set.univ)
    (hsyn : tV.J = tW.Kᶜ ∧ tW.J = tV.Kᶜ)
    (hind : (∀ r ∈ tV.K, ∀ d (e : E r), P.cond r d e → ∀ j ∈ tW.U, P.next r d e j = d j) ∧
      (∀ r ∈ tW.K, ∀ d (e : E r), P.cond r d e → ∀ j ∈ tV.U, P.next r d e j = d j))
    (hori : ∀ r ∈ tV.J ∩ tW.J, ∀ d (e : E r), P.cond r d e → ψ d →
      tV.cond r d e ∧ tW.cond r d e ∧ tV.sync r d e = tW.sync r d e ∧
        tV.act r d e + tW.act r d e = P.act r d e)
    (hcom : ∀ r ∈ tV.J ∩ tW.J, ∀ d (e : E r) d' (e' : E r), tV.cond r d e → tW.cond r d' e' →
      tV.sync r d e = tW.sync r d' e' →
      ∃ (dρ : (j : N) → D j) (eρ : E r), (∀ j ∈ tV.U, dρ j = d j) ∧ (∀ j ∈ tW.U, dρ j = d' j) ∧
        P.cond r dρ eρ ∧ tV.act r d e + tW.act r d' e' = P.act r dρ eρ ∧
        (∀ j ∈ tV.U, P.next r d e j = P.next r dρ eρ j) ∧
        (∀ j ∈ tW.U, P.next r d' e' j = P.next r dρ eρ j))
    (hinv : IsInvariant P ψ) (ι₀ : (j : N) → D j) (hψ₀ : ψ ι₀) :
    LTS.Bisimilarity (relabel P.lts (Multiset.map .act)) (composition P lab tV tW) ι₀
      (proj tV.U ι₀, proj tW.U ι₀) := by
  refine ⟨fun ι s => ψ ι ∧ s = (proj tV.U ι, proj tW.U ι), ⟨hψ₀, rfl⟩, ?_⟩
  rintro ι s ⟨hψ, rfl⟩ μ
  constructor
  · -- A step of `P` is matched by the composition.
    rintro ι' ⟨μ₀, ⟨r, e, hc, rfl, rfl⟩, rfl⟩
    by_cases hV : r ∈ tV.K
    · refine ⟨(proj tV.U (P.next r ι e), proj tW.U ι), ?_, hinv r ι e hc hψ, ?_⟩
      · refine composition_tr_iff.mpr ⟨(P.act r ι e).map Atom.act + {Atom.tag},
          Or.inl ⟨⟨r, e, ι, rfl, rfl, Or.inr ⟨hV, hc, rfl⟩⟩, rfl⟩, ?_, ?_⟩
        · rw [gamma_indep, filter_sync_indep]
          exact allowed_indep (Or.inl hV) ι e
        · rw [gamma_indep, filter_sync_indep, filter_tag_indep]
      · rw [proj_eq_iff.mpr (hind.1 r hV ι e hc)]
    by_cases hW : r ∈ tW.K
    · refine ⟨(proj tV.U ι, proj tW.U (P.next r ι e)), ?_, hinv r ι e hc hψ, ?_⟩
      · refine composition_tr_iff.mpr ⟨(P.act r ι e).map Atom.act + {Atom.tag},
          Or.inr (Or.inl ⟨⟨r, e, ι, rfl, rfl, Or.inr ⟨hW, hc, rfl⟩⟩, rfl⟩), ?_, ?_⟩
        · rw [gamma_indep, filter_sync_indep]
          exact allowed_indep (Or.inr hW) ι e
        · rw [gamma_indep, filter_sync_indep, filter_tag_indep]
      · rw [proj_eq_iff.mpr (hind.2 r hW ι e hc)]
    · have hr : r ∈ tV.J ∩ tW.J := by
        rw [hsyn.1, hsyn.2]
        exact ⟨hW, hV⟩
      obtain ⟨c1, c2, hs, ha⟩ := hori r hr ι e hc hψ
      refine ⟨(proj tV.U (P.next r ι e), proj tW.U (P.next r ι e)), ?_, hinv r ι e hc hψ, rfl⟩
      refine composition_tr_iff.mpr ⟨(tV.act r ι e).map Atom.act +
          {Atom.syncOf .left r (tV.sync r ι e)} +
          ((tW.act r ι e).map Atom.act + {Atom.syncOf .right r (tW.sync r ι e)}),
        Or.inr (Or.inr ⟨_, _, ⟨r, e, ι, rfl, rfl, Or.inl ⟨hr.1, hV, c1, rfl⟩⟩,
          ⟨r, e, ι, rfl, rfl, Or.inl ⟨hr.2, hW, c2, rfl⟩⟩, rfl⟩), ?_, ?_⟩
      · rw [hs, gamma_pair_eq, filter_sync_pair]
        refine ⟨r, ι, e, Or.inl ?_⟩
        rw [← ha, Multiset.map_add, Multiset.map_add, map_label_acts, map_label_acts]
      · rw [hs, gamma_pair_eq, filter_sync_pair, ← Multiset.map_add, filter_tag_acts, ha]
  · -- A step of the composition is matched by `P`.
    intro s' hT
    obtain ⟨ω₀, hpar, hA, rfl⟩ := composition_tr_iff.mp hT
    obtain ⟨s'1, s'2⟩ := s'
    rcases hpar with ⟨hV, hs2⟩ | ⟨hW, hs1⟩ | ⟨ω₁, ω₂, hV, hW, rfl⟩
    · obtain ⟨i, e, d, hd, hu', ⟨_, _, _, rfl⟩ | ⟨hiK, hc, rfl⟩⟩ := hV
      · rw [gamma_single] at hA
        exact (not_allowed_syncOf (s := .left) (i := i) (h := tV.sync i d e) (by simp) hA).elim
      · obtain ⟨hc', ha', hn'⟩ := tV.independent i hiK d ι e (proj_eq_iff.mp hd)
        have hc'' := hc'.mp hc
        refine ⟨P.next i ι e, ⟨P.act i ι e, ⟨i, e, hc'', rfl, rfl⟩, ?_⟩, hinv i ι e hc'' hψ, ?_⟩
        · rw [gamma_indep, filter_sync_indep, filter_tag_indep, ha']
        · simp only at hu' hs2
          subst hu' hs2
          rw [proj_eq_iff.mpr hn', proj_eq_iff.mpr (hind.1 i hiK ι e hc'')]
    · obtain ⟨i, e, d, hd, hu', ⟨_, _, _, rfl⟩ | ⟨hiK, hc, rfl⟩⟩ := hW
      · rw [gamma_single] at hA
        exact (not_allowed_syncOf (s := .right) (i := i) (h := tW.sync i d e) (by simp) hA).elim
      · obtain ⟨hc', ha', hn'⟩ := tW.independent i hiK d ι e (proj_eq_iff.mp hd)
        have hc'' := hc'.mp hc
        refine ⟨P.next i ι e, ⟨P.act i ι e, ⟨i, e, hc'', rfl, rfl⟩, ?_⟩, hinv i ι e hc'' hψ, ?_⟩
        · rw [gamma_indep, filter_sync_indep, filter_tag_indep, ha']
        · simp only at hu' hs1
          subst hu' hs1
          rw [proj_eq_iff.mpr hn', proj_eq_iff.mpr (hind.2 i hiK ι e hc'')]
    · obtain ⟨i, e, d, hd, hu, ⟨hiJ, hiK, hci, rfl⟩ | ⟨hiK, hc, rfl⟩⟩ := hV <;>
        obtain ⟨i', e', d', hd', hu', ⟨hiJ', hiK', hci', rfl⟩ | ⟨hiK', hc', rfl⟩⟩ := hW
      · rw [gamma_pair] at hA ⊢
        split_ifs at hA ⊢ with hp
        · simp only [Prod.mk.injEq] at hp
          obtain ⟨rfl, hsy⟩ := hp
          obtain ⟨dρ, eρ, hρV, hρW, hcρ, haρ, hnV, hnW⟩ :=
            hcom i ⟨hiJ, hiJ'⟩ d e d' e' hci hci' hsy
          have hρ : dρ = ι := by
            funext j
            have hj : j ∈ tV.U ∪ tW.U := hcov ▸ Set.mem_univ j
            rcases hj with hj | hj
            · rw [hρV j hj]
              exact proj_eq_iff.mp hd j hj
            · rw [hρW j hj]
              exact proj_eq_iff.mp hd' j hj
          subst hρ
          refine ⟨P.next i dρ eρ, ⟨P.act i dρ eρ, ⟨i, eρ, hcρ, rfl, rfl⟩, ?_⟩,
            hinv i dρ eρ hcρ hψ, ?_⟩
          · rw [filter_sync_pair, ← Multiset.map_add, filter_tag_acts, haρ]
          · simp only at hu hu'
            subst hu hu'
            rw [proj_eq_iff.mpr hnV, proj_eq_iff.mpr hnW]
        · exact (not_allowed_syncOf (s := .left) (i := i) (h := tV.sync i d e) (by simp) hA).elim
      · rw [gamma_dep_left] at hA
        exact (not_allowed_syncOf (s := .left) (i := i) (h := tV.sync i d e) (by simp) hA).elim
      · rw [gamma_dep_right] at hA
        exact (not_allowed_syncOf (s := .right) (i := i') (h := tW.sync i' d' e') (by simp) hA).elim
      · rw [gamma_two_tags] at hA
        refine (allowed_not_two_tags (H := H) (P := P) (lab := lab) (K := tV.K ∪ tW.K) (P.act i d e)
          (P.act i' d' e') ?_).elim
        rwa [Multiset.filter_add, filter_sync_indep, filter_sync_indep] at hA

/-- **Theorem 5.3 of [Laveaux2021b].** See `InvariantCleaveValid`. -/
theorem invariantCleaveValid (P : Lpe N I D E Act) (lab : Act → Λ) (tV tW : SeparationTuple P H)
    (ψ : ((j : N) → D j) → Prop) : InvariantCleaveValid P lab tV tW ψ := by
  intro hcov hcl hinv ι hψ
  exact core P lab (tV.restrict ψ (tV.J ∩ tW.J)) (tW.restrict ψ (tV.J ∩ tW.J)) ψ hcov hcl.syn
    hcl.ind
    (fun r hr d e hc hψd =>
      have h := hcl.ori r hr d e hc
      ⟨⟨h.1, fun _ => hψd⟩, ⟨h.2.1, fun _ => hψd⟩, h.2.2.1, h.2.2.2⟩)
    (fun r hr d e d' e' h1 h2 h3 => hcl.com r hr d e d' e' h1.1 h2.1 h3) hinv ι hψ

/-! ## Theorem 4.8 -/

/-- **Theorem 4.8 of [Laveaux2021b].** See `CleaveValid`. -/
theorem cleaveValid (P : Lpe N I D E Act) (lab : Act → Λ) (tV tW : SeparationTuple P H) :
    CleaveValid P lab tV tW := fun hcov hcl ι =>
  core P lab tV tW (fun _ => True) hcov hcl.syn hcl.ind (fun r hr d e hc _ => hcl.ori r hr d e hc)
    hcl.com (fun _ _ _ _ _ => trivial) ι trivial

/-! ## The parameters must be covered -/

/-- **A cleave that leaves out a parameter need not be valid.** See `CleaveWithoutCoverUnsound`. -/
theorem cleaveWithoutCoverUnsound : CleaveWithoutCoverUnsound := by
  let P : Lpe Unit Unit (fun _ => Bool) (fun _ => Unit) Unit :=
    { cond := fun _ d _ => d () = true, act := fun _ _ _ => {()}, next := fun _ d _ => d }
  let tV : SeparationTuple P Unit :=
    { U := ∅, K := ∅, J := Set.univ, cond := fun _ d _ => d () = true,
      act := fun _ _ _ => {()}, sync := fun _ _ _ => (), K_subset_J := Set.empty_subset _,
      independent := fun _ h => h.elim }
  let tW : SeparationTuple P Unit :=
    { U := ∅, K := ∅, J := Set.univ, cond := fun _ _ _ => True,
      act := fun _ _ _ => 0, sync := fun _ _ _ => (), K_subset_J := Set.empty_subset _,
      independent := fun _ h => h.elim }
  refine ⟨P, tV, tW, fun _ => false, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨Set.compl_empty.symm, Set.compl_empty.symm⟩
  · exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  · intro r _ d e hc
    exact ⟨hc, trivial, rfl, by simp [tV, tW, P]⟩
  · intro r _ d e d' e' hc _ _
    exact ⟨d, e, fun _ h => h.elim, fun _ h => h.elim, hc, by simp [tV, tW, P],
      fun _ h => h.elim, fun _ h => h.elim⟩
  · intro hb
    have hV : ∀ (d d' : Unit → Bool), proj (∅ : Set Unit) d = proj ∅ d' := fun _ _ =>
      funext fun (j : ↥(∅ : Set Unit)) => False.elim j.2
    -- The composition performs the action, which `P` cannot when its parameter is `false`.
    have htr : (composition P id tV tW).Tr (proj tV.U (fun _ => false), proj tW.U (fun _ => false))
        ((({()} : Multiset Unit).map Atom.act + (0 : Multiset Unit).map Atom.act))
        (proj tV.U (fun _ => false), proj tW.U (fun _ => false)) := by
      refine composition_tr_iff.mpr ⟨(({()} : Multiset Unit).map Atom.act +
          {Atom.syncOf .left () ()}) + ((0 : Multiset Unit).map Atom.act +
          {Atom.syncOf .right () ()}),
        Or.inr (Or.inr ⟨_, _, ⟨(), (), fun _ => true, hV (fun _ => true) (fun _ => false),
          hV (fun _ => false) (fun _ => true),
          Or.inl ⟨Set.mem_univ _, fun h => h.elim, rfl, rfl⟩⟩,
          ⟨(), (), fun _ => false, rfl, rfl,
            Or.inl ⟨Set.mem_univ _, fun h => h.elim, trivial, rfl⟩⟩, rfl⟩), ?_, ?_⟩
      · rw [gamma_pair_eq, filter_sync_pair]
        refine ⟨(), fun _ => true, (), Or.inl ?_⟩
        rw [Multiset.map_add, map_label_acts, map_label_acts]
        rfl
      · rw [gamma_pair_eq, filter_sync_pair, ← Multiset.map_add, filter_tag_acts]
    obtain ⟨_, ⟨_, ⟨_, _, hc, _, _⟩, _⟩, _⟩ := hb.follow_snd htr
    simp [P] at hc

end MercLib.Cleave
