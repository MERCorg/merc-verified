module

public import MercLib.Algorithms.ParityGame.SymbolicAttractor
import all MercLib.Util.Proofs.While_Proofs
import all MercLib.Theory.ParityGame.Proofs.Attractor_Proofs

@[expose] public section

/-!
# Proofs: symbolic attractor algorithms with layers

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorems are
stated in `Challenges/ParityGame.lean` (human-vetted).
-/

namespace MercLib.ParityGame

variable {V S : Type*}

/-! ### `SetModel` without `preSat` (reused by `VerifyStrategy_Proofs`) -/

/-- The subset of `SetModel` laws needed by `controlPredecessors`, `attrFrontier`, `attrChaining`,
    and `chainLayers` (omitting `card`, `allVertices`, `prios`, `succGroup`, and `preSat`, so that
    `restrictOps` satisfies it without needing `preSat`). -/
private structure BaseSetModel (V : Type*) (G : Game V) {S : Type*} (O : SetOps S) where
  denote : S → Set V
  Valid : S → Prop
  denote_finite : ∀ a, Valid a → (denote a).Finite
  ext : ∀ a b, Valid a → Valid b → (a = b ↔ denote a = denote b)
  empty_valid : Valid O.empty
  empty_denote : denote O.empty = ∅
  union_valid : ∀ a b, Valid a → Valid b → Valid (O.union a b)
  union_denote : ∀ a b, Valid a → Valid b → denote (O.union a b) = denote a ∪ denote b
  inter_valid : ∀ a b, Valid a → Valid b → Valid (O.inter a b)
  inter_denote : ∀ a b, Valid a → Valid b → denote (O.inter a b) = denote a ∩ denote b
  diff_valid : ∀ a b, Valid a → Valid b → Valid (O.diff a b)
  diff_denote : ∀ a b, Valid a → Valid b → denote (O.diff a b) = denote a \ denote b
  playerSet_valid : ∀ α, Valid (O.playerSet α)
  playerSet_denote : ∀ α, denote (O.playerSet α) = {v | G.owner v = α}
  groupEdge : Fin O.numGroups → V → V → Prop
  edge_eq : ∀ v w, G.edge v w ↔ ∃ g, groupEdge g v w
  preGroup_valid : ∀ g u v, Valid u → Valid v → Valid (O.preGroup g u v)
  preGroup_denote : ∀ g u v, Valid u → Valid v →
    denote (O.preGroup g u v) = {x ∈ denote u | ∃ y ∈ denote v, groupEdge g x y}

private def SetModel.toBase {G : Game V} {O : SetOps S} (M : SetModel V G O) :
    BaseSetModel V G O where
  denote := M.denote
  Valid := M.Valid
  denote_finite := M.denote_finite
  ext := M.ext
  empty_valid := M.empty_valid
  empty_denote := M.empty_denote
  union_valid := M.union_valid
  union_denote := M.union_denote
  inter_valid := M.inter_valid
  inter_denote := M.inter_denote
  diff_valid := M.diff_valid
  diff_denote := M.diff_denote
  playerSet_valid := M.playerSet_valid
  playerSet_denote := M.playerSet_denote
  groupEdge := M.groupEdge
  edge_eq := M.edge_eq
  preGroup_valid := M.preGroup_valid
  preGroup_denote := M.preGroup_denote

private theorem player_eq_opp_iff (p α : Player) : p = α.opp ↔ p ≠ α := by
  cases p <;> cases α <;> decide

private theorem BaseSetModel.isEmpty_iff {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    {a : S} (ha : M.Valid a) : O.isEmpty a = true ↔ M.denote a = ∅ := by
  unfold SetOps.isEmpty
  rw [@decide_eq_true_iff _ (O.decEq a O.empty), M.ext a O.empty ha M.empty_valid, M.empty_denote]

private theorem BaseSetModel.isEmpty_false_iff {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    {a : S} (ha : M.Valid a) : O.isEmpty a = false ↔ (M.denote a).Nonempty := by
  rw [Bool.eq_false_iff, ne_eq, M.isEmpty_iff ha, Set.nonempty_iff_ne_empty]

private theorem BaseSetModel.pre_foldl_spec {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    {u v : S} (hu : M.Valid u) (hv : M.Valid v) :
    ∀ (gs : List (Fin O.numGroups)) (acc : S), M.Valid acc →
      let res := gs.foldl (fun acc g => O.union acc (O.preGroup g u v)) acc
      M.Valid res ∧ M.denote res =
        M.denote acc ∪ {x ∈ M.denote u | ∃ g ∈ gs, ∃ y ∈ M.denote v, M.groupEdge g x y}
  | [], acc, hacc => by
    refine ⟨hacc, ?_⟩
    ext x
    simp
  | g :: gs, acc, hacc => by
    have hg : M.Valid (O.preGroup g u v) := M.preGroup_valid g u v hu hv
    have hun : M.Valid (O.union acc (O.preGroup g u v)) := M.union_valid acc _ hacc hg
    obtain ⟨hval, hden⟩ := M.pre_foldl_spec hu hv gs (O.union acc (O.preGroup g u v)) hun
    refine ⟨hval, ?_⟩
    rw [List.foldl_cons, hden, M.union_denote _ _ hacc hg, M.preGroup_denote g u v hu hv]
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
    grind

private theorem BaseSetModel.pre_spec {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    {u v : S} (hu : M.Valid u) (hv : M.Valid v) :
    M.Valid (O.pre u v) ∧
      M.denote (O.pre u v) = {x ∈ M.denote u | ∃ y ∈ M.denote v, G.edge x y} := by
  unfold SetOps.pre
  obtain ⟨hval, hden⟩ := M.pre_foldl_spec hu hv (List.finRange O.numGroups) O.empty M.empty_valid
  refine ⟨hval, ?_⟩
  rw [hden, M.empty_denote, Set.empty_union]
  ext x
  simp only [Set.mem_ofPred_eq, List.mem_finRange, true_and, M.edge_eq]
  grind

private theorem BaseSetModel.filterForced_foldl_spec {G : Game V} {O : SetOps S}
    (M : BaseSetModel V G O) {outside : S} (hout : M.Valid outside) :
    ∀ (gs : List (Fin O.numGroups)) (acc : S), M.Valid acc →
      let res := gs.foldl (fun r g => O.diff r (O.preGroup g r outside)) acc
      M.Valid res ∧ M.denote res =
        {x ∈ M.denote acc | ∀ g ∈ gs, ∀ y ∈ M.denote outside, ¬ M.groupEdge g x y}
  | [], acc, hacc => by
    refine ⟨hacc, ?_⟩
    ext x
    simp
  | g :: gs, acc, hacc => by
    have hg : M.Valid (O.preGroup g acc outside) := M.preGroup_valid g acc outside hacc hout
    have hdiff : M.Valid (O.diff acc (O.preGroup g acc outside)) := M.diff_valid acc _ hacc hg
    obtain ⟨hval, hden⟩ := M.filterForced_foldl_spec hout gs _ hdiff
    refine ⟨hval, ?_⟩
    rw [List.foldl_cons, hden, M.diff_denote _ _ hacc hg, M.preGroup_denote g acc outside hacc hout]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, List.mem_cons]
    grind

private theorem BaseSetModel.filterForced_forIn_spec {G : Game V} {O : SetOps S}
    (M : BaseSetModel V G O) {init outside : S} (hinit : M.Valid init) (hout : M.Valid outside) :
    let res := (forIn (m := Id) (List.finRange O.numGroups) init
      (fun g r => pure (ForInStep.yield (O.diff r (O.preGroup g r outside))))).run
    M.Valid res ∧ M.denote res =
      {x ∈ M.denote init | ∀ y ∈ M.denote outside, ¬ G.edge x y} := by
  have hfold : (forIn (m := Id) (List.finRange O.numGroups) init
      (fun g r => pure (ForInStep.yield (O.diff r (O.preGroup g r outside))))).run =
      (List.finRange O.numGroups).foldl (fun r g => O.diff r (O.preGroup g r outside)) init := by
    rw [List.forIn_pure_yield_eq_foldl]
    rfl
  rw [hfold]
  obtain ⟨hval, hden⟩ := M.filterForced_foldl_spec hout (List.finRange O.numGroups) init hinit
  refine ⟨hval, ?_⟩
  rw [hden]
  ext x
  simp only [Set.mem_ofPred_eq, List.mem_finRange, true_imp_iff, M.edge_eq]
  grind

private theorem BaseSetModel.controlPredecessors_spec {G : Game V} {O : SetOps S}
    (M : BaseSetModel V G O) (α : Player) {todo u outside : S}
    (htodo : M.Valid todo) (hu : M.Valid u) (hout : M.Valid outside) :
    let res := controlPredecessors O α todo u outside O.empty
    M.Valid res ∧ M.denote res =
      {x ∈ M.denote u |
        (G.owner x = α ∧ ∃ y ∈ M.denote todo, G.edge x y) ∨
        (G.owner x ≠ α ∧ (∃ y ∈ M.denote todo, G.edge x y) ∧
          ∀ y ∈ M.denote outside, ¬ G.edge x y)} := by
  unfold controlPredecessors
  dsimp only [Id.run_bind, Id.run_pure]
  have haC : M.Valid (O.inter u (O.playerSet α)) := M.inter_valid u _ hu (M.playerSet_valid α)
  obtain ⟨haP_v, haP_d⟩ := M.pre_spec haC htodo
  have hoI : M.Valid (O.inter u (O.playerSet α.opp)) :=
    M.inter_valid u _ hu (M.playerSet_valid α.opp)
  have hoC : M.Valid (O.diff (O.inter u (O.playerSet α.opp)) O.empty) :=
    M.diff_valid _ _ hoI M.empty_valid
  obtain ⟨hf0_v, hf0_d⟩ := M.pre_spec hoC htodo
  obtain ⟨hf_v, hf_d⟩ := M.filterForced_forIn_spec hf0_v hout
  refine ⟨M.union_valid _ _ haP_v hf_v, ?_⟩
  rw [M.union_denote _ _ haP_v hf_v, haP_d, hf_d, hf0_d,
    M.inter_denote _ _ hu (M.playerSet_valid α),
    M.diff_denote _ _ hoI M.empty_valid, M.empty_denote,
    M.inter_denote _ _ hu (M.playerSet_valid α.opp),
    M.playerSet_denote α, M.playerSet_denote α.opp]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff,
    Set.mem_empty_iff_false, not_false_eq_true, and_true, player_eq_opp_iff]
  grind

/-! ### Partial attractor layering invariant -/

/-- A valid partial attractor layering `ls` of `U` for player `α` inside `X`, whose union is `Z`.
    Once `Z` is closed under control predecessors inside `X`, `Z = G.attr X α U` and
    `G.AttrLayers X α U ls`. -/
private structure LayerInv (G : Game V) (X : Set V) (α : Player) (U Z : Set V)
    (ls : List (Set V)) : Prop where
  hne : ls ≠ []
  head : ls[0]'(List.length_pos_of_ne_nil hne) = U
  pw : ls.Pairwise Disjoint
  union_eq : (⋃ i : Fin ls.length, ls[i]) = Z
  sub : Z ⊆ X
  step : ∀ (i : ℕ) (hi : i < ls.length), 0 < i → ∀ v ∈ ls[i],
    (G.owner v = α →
      ∃ (j : ℕ) (hj : j < i), ∃ w ∈ ls[j]'(Nat.lt_trans hj hi), G.edge v w) ∧
    (G.owner v ≠ α →
      ∀ w ∈ X, G.edge v w → ∃ (j : ℕ) (hj : j < i), w ∈ ls[j]'(Nat.lt_trans hj hi))

private theorem LayerInv.init {G : Game V} {X : Set V} {α : Player} {U : Set V} (hUX : U ⊆ X) :
    LayerInv G X α U U [U] where
  hne := List.cons_ne_nil _ _
  head := rfl
  pw := List.pairwise_singleton _ _
  union_eq := by
    ext x
    simp
  sub := hUX
  step := fun i hi hpos => by
    simp only [List.length_singleton] at hi
    omega

private theorem LayerInv.mem_of_mem_union {G : Game V} {X : Set V} {α : Player} {U Z : Set V}
    {ls : List (Set V)} (h : LayerInv G X α U Z ls) {w : V} (hw : w ∈ Z) :
    ∃ (j : ℕ) (hj : j < ls.length), w ∈ ls[j] := by
  rw [← h.union_eq, Set.mem_iUnion] at hw
  obtain ⟨⟨j, hj⟩, hmem⟩ := hw
  exact ⟨j, hj, hmem⟩

private theorem LayerInv.snoc {G : Game V} {X : Set V} {α : Player} {U Z L : Set V}
    {ls : List (Set V)} (h : LayerInv G X α U Z ls)
    (hLX : L ⊆ X) (hdisj : Disjoint Z L)
    (hstep : ∀ v ∈ L,
      (G.owner v = α → ∃ w ∈ Z, G.edge v w) ∧
      (G.owner v ≠ α → ∀ w ∈ X, G.edge v w → w ∈ Z)) :
    LayerInv G X α U (Z ∪ L) (ls ++ [L]) where
  hne := by simp [h.hne]
  head := by
    rw [List.getElem_append_left (List.length_pos_of_ne_nil h.hne)]
    exact h.head
  pw := by
    rw [List.pairwise_append]
    refine ⟨h.pw, List.pairwise_singleton _ _, fun A hA B hB => ?_⟩
    simp only [List.mem_singleton] at hB
    subst hB
    have hAZ : A ⊆ Z := by
      rw [← h.union_eq]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
      exact Set.subset_iUnion (fun k : Fin ls.length => ls[k]) ⟨i, hi⟩
    exact hdisj.mono_left hAZ
  union_eq := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Fin.getElem_fin]
    constructor
    · rintro ⟨⟨i, hi⟩, hmem⟩
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < ls.length
      · rw [List.getElem_append_left hlt] at hmem
        left
        rw [← h.union_eq, Set.mem_iUnion]
        exact ⟨⟨i, hlt⟩, hmem⟩
      · have heq : i = ls.length := by omega
        subst heq
        rw [List.getElem_append_right (le_refl _)] at hmem
        right
        simpa using hmem
    · rintro (hx | hx)
      · obtain ⟨j, hj, hmem⟩ := h.mem_of_mem_union hx
        refine ⟨⟨j, by simp; omega⟩, ?_⟩
        rw [List.getElem_append_left hj]
        exact hmem
      · refine ⟨⟨ls.length, by simp⟩, ?_⟩
        rw [List.getElem_append_right (le_refl _)]
        simpa using hx
  sub := Set.union_subset h.sub hLX
  step := fun i hi hpos v hv => by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < ls.length
    · rw [List.getElem_append_left hlt] at hv
      obtain ⟨hα, hopp⟩ := h.step i hlt hpos v hv
      refine ⟨fun ho => ?_, fun ho w hwX he => ?_⟩
      · obtain ⟨j, hj, w, hw, he⟩ := hα ho
        refine ⟨j, hj, w, ?_, he⟩
        rw [List.getElem_append_left (Nat.lt_trans hj hlt)]
        exact hw
      · obtain ⟨j, hj, hw⟩ := hopp ho w hwX he
        refine ⟨j, hj, ?_⟩
        rw [List.getElem_append_left (Nat.lt_trans hj hlt)]
        exact hw
    · have heq : i = ls.length := by omega
      subst heq
      rw [List.getElem_append_right (le_refl _)] at hv
      simp only [Nat.sub_self, List.getElem_singleton] at hv
      obtain ⟨hα, hopp⟩ := hstep v hv
      refine ⟨fun ho => ?_, fun ho w hwX he => ?_⟩
      · obtain ⟨w, hwZ, he⟩ := hα ho
        obtain ⟨j, hj, hwj⟩ := h.mem_of_mem_union hwZ
        refine ⟨j, hj, w, ?_, he⟩
        rw [List.getElem_append_left hj]
        exact hwj
      · have hwZ := hopp ho w hwX he
        obtain ⟨j, hj, hwj⟩ := h.mem_of_mem_union hwZ
        refine ⟨j, hj, ?_⟩
        rw [List.getElem_append_left hj]
        exact hwj

private theorem LayerInv.append_alpha {G : Game V} {X : Set V} {α : Player} {U Z P : Set V}
    {ls ls₂ : List (Set V)} (h : LayerInv G X α U Z ls)
    (hPX : P ⊆ X) (hPα : ∀ v ∈ P, G.owner v = α) (hdisj : Disjoint Z P)
    (hpw₂ : ls₂.Pairwise Disjoint)
    (hunion₂ : (⋃ i : Fin ls₂.length, ls₂[i]) = P)
    (hstep₂ : ∀ (i : ℕ) (hi : i < ls₂.length), ∀ v ∈ ls₂[i],
      ∃ w, G.edge v w ∧ (w ∈ Z ∨ ∃ (j : ℕ) (hj : j < i), w ∈ ls₂[j]'(Nat.lt_trans hj hi))) :
    LayerInv G X α U (Z ∪ P) (ls ++ ls₂) where
  hne := by simp [h.hne]
  head := by
    rw [List.getElem_append_left (List.length_pos_of_ne_nil h.hne)]
    exact h.head
  pw := by
    rw [List.pairwise_append]
    refine ⟨h.pw, hpw₂, fun A hA B hB => ?_⟩
    have hAZ : A ⊆ Z := by
      rw [← h.union_eq]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
      exact Set.subset_iUnion (fun k : Fin ls.length => ls[k]) ⟨i, hi⟩
    have hBP : B ⊆ P := by
      rw [← hunion₂]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
      exact Set.subset_iUnion (fun k : Fin ls₂.length => ls₂[k]) ⟨i, hi⟩
    exact hdisj.mono hAZ hBP
  union_eq := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Fin.getElem_fin]
    constructor
    · rintro ⟨⟨i, hi⟩, hmem⟩
      rw [List.length_append] at hi
      by_cases hlt : i < ls.length
      · rw [List.getElem_append_left hlt] at hmem
        left
        rw [← h.union_eq, Set.mem_iUnion]
        exact ⟨⟨i, hlt⟩, hmem⟩
      · dsimp only at hmem
        rw [List.getElem_append_right (by omega)] at hmem
        right
        rw [← hunion₂, Set.mem_iUnion]
        exact ⟨⟨i - ls.length, by omega⟩, hmem⟩
    · rintro (hx | hx)
      · obtain ⟨j, hj, hmem⟩ := h.mem_of_mem_union hx
        refine ⟨⟨j, by simp; omega⟩, ?_⟩
        rw [List.getElem_append_left hj]
        exact hmem
      · rw [← hunion₂, Set.mem_iUnion] at hx
        obtain ⟨⟨j, hj⟩, hmem⟩ := hx
        refine ⟨⟨ls.length + j, by simp; omega⟩, ?_⟩
        dsimp only
        rw [List.getElem_append_right (by omega)]
        simpa using hmem
  sub := Set.union_subset h.sub hPX
  step := fun i hi hpos v hv => by
    rw [List.length_append] at hi
    by_cases hlt : i < ls.length
    · rw [List.getElem_append_left hlt] at hv
      obtain ⟨hα, hopp⟩ := h.step i hlt hpos v hv
      refine ⟨fun ho => ?_, fun ho w hwX he => ?_⟩
      · obtain ⟨j, hj, w, hw, he⟩ := hα ho
        refine ⟨j, hj, w, ?_, he⟩
        rw [List.getElem_append_left (Nat.lt_trans hj hlt)]
        exact hw
      · obtain ⟨j, hj, hw⟩ := hopp ho w hwX he
        refine ⟨j, hj, ?_⟩
        rw [List.getElem_append_left (Nat.lt_trans hj hlt)]
        exact hw
    · rw [List.getElem_append_right (by omega)] at hv
      have hvP : v ∈ P := by
        rw [← hunion₂, Set.mem_iUnion]
        exact ⟨⟨i - ls.length, by omega⟩, hv⟩
      refine ⟨fun _ => ?_, fun ho => absurd (hPα v hvP) ho⟩
      obtain ⟨w, he, hwZ | ⟨j, hj, hwj⟩⟩ := hstep₂ (i - ls.length) (by omega) v hv
      · obtain ⟨k, hk, hwk⟩ := h.mem_of_mem_union hwZ
        refine ⟨k, by omega, w, ?_, he⟩
        rw [List.getElem_append_left hk]
        exact hwk
      · refine ⟨ls.length + j, by omega, w, ?_, he⟩
        rw [List.getElem_append_right (by omega)]
        simpa using hwj

private theorem LayerInv.layer_subset_attrStage {G : Game V} {X : Set V} {α : Player}
    {U Z : Set V} {ls : List (Set V)} (h : LayerInv G X α U Z ls) :
    ∀ (i : ℕ) (hi : i < ls.length), ls[i] ⊆ G.attrStage X α U i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi v hv
    cases i with
    | zero =>
      rw [h.head] at hv
      exact hv
    | succ k =>
      have hvX : v ∈ X := by
        apply h.sub
        rw [← h.union_eq, Set.mem_iUnion]
        exact ⟨⟨k + 1, hi⟩, hv⟩
      obtain ⟨hα, hopp⟩ := h.step (k + 1) hi (Nat.succ_pos k) v hv
      simp only [Game.attrStage, Set.mem_union, Set.mem_ofPred_eq]
      right
      refine ⟨hvX, ?_⟩
      by_cases ho : G.owner v = α
      · left
        obtain ⟨j, hj, w, hw, he⟩ := hα ho
        have hwk : w ∈ G.attrStage X α U k :=
          G.attrStage_mono X α U (Nat.le_of_lt_succ hj) (ih j hj (Nat.lt_trans hj hi) hw)
        exact ⟨ho, w, hwk, he⟩
      · right
        refine ⟨ho, fun w hwX he => ?_⟩
        obtain ⟨j, hj, hw⟩ := hopp ho w hwX he
        exact G.attrStage_mono X α U (Nat.le_of_lt_succ hj) (ih j hj (Nat.lt_trans hj hi) hw)

private theorem LayerInv.subset_attr {G : Game V} {X : Set V} {α : Player} {U Z : Set V}
    {ls : List (Set V)} (h : LayerInv G X α U Z ls) : Z ⊆ G.attr X α U := by
  intro v hv
  obtain ⟨i, hi, hvi⟩ := h.mem_of_mem_union hv
  exact ⟨i, h.layer_subset_attrStage i hi hvi⟩

private theorem LayerInv.toAttr_and_attrLayers {G : Game V} {X : Set V} {α : Player}
    {U Z : Set V} {ls : List (Set V)} (h : LayerInv G X α U Z ls)
    (hclosed_α : ∀ v ∈ X \ Z, G.owner v = α → ∀ w ∈ Z, ¬ G.edge v w)
    (hclosed_opp : ∀ v ∈ X \ Z, G.owner v ≠ α → ∃ w ∈ X \ Z, G.edge v w) :
    Z = G.attr X α U ∧ G.AttrLayers X α U ls := by
  have hUZ : U ⊆ Z := by
    intro v hv
    rw [← h.union_eq, Set.mem_iUnion]
    refine ⟨⟨0, List.length_pos_of_ne_nil h.hne⟩, ?_⟩
    simp only [Fin.getElem_fin]
    rwa [h.head]
  have hstage : ∀ k, G.attrStage X α U k ⊆ Z := by
    intro k
    induction k with
    | zero => exact hUZ
    | succ k ih =>
      intro v hv
      simp only [Game.attrStage, Set.mem_union, Set.mem_ofPred_eq] at hv
      rcases hv with hv | ⟨hvX, ⟨ho, w, hwk, he⟩ | ⟨ho, hall⟩⟩
      · exact ih hv
      · by_contra hvZ
        exact hclosed_α v ⟨hvX, hvZ⟩ ho w (ih hwk) he
      · by_contra hvZ
        obtain ⟨w, ⟨hwX, hwZ⟩, he⟩ := hclosed_opp v ⟨hvX, hvZ⟩ ho
        exact hwZ (ih (hall w hwX he))
  have hZeq : Z = G.attr X α U := by
    refine Set.Subset.antisymm h.subset_attr ?_
    rintro v ⟨k, hk⟩
    exact hstage k hk
  refine ⟨hZeq, h.hne, h.head, h.pw, hZeq ▸ h.union_eq, h.step⟩

private theorem ncard_sdiff_lt_of_nonempty {A B : Set V} (hfin : A.Finite)
    (hBA : B ⊆ A) (hB : B.Nonempty) : (A \ B).ncard < A.ncard := by
  refine Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => ?_⟩ hfin
  obtain ⟨x, hx⟩ := hB
  exact (h (hBA hx)).2 hx

private theorem preReach_mem_union {G : Game V} {C X : Set V} {x : V}
    (h : G.PreReach C X x) : x ∈ C ∪ X := by
  cases h with
  | base hx => exact Or.inr hx
  | step hx _ _ => exact Or.inl hx

/-! ### `attrFrontier` and `attrChaining` over `BaseSetModel` -/

/-- Shared outer-loop invariant for `attrFrontier` and `attrChaining`. -/
private structure FrontierInv {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    (X : S) (α : Player) (U : S) (Z todo outside : S) (layers : List S) : Prop where
  hZ : M.Valid Z
  htodo : M.Valid todo
  hout : M.Valid outside
  hlayers : ∀ L ∈ layers, M.Valid L
  htodo_sub : M.denote todo ⊆ M.denote Z
  hout_eq : M.denote outside = M.denote X \ M.denote Z
  hinv : LayerInv G (M.denote X) α (M.denote U) (M.denote Z) (layers.map M.denote)
  hclosed_α : ∀ v ∈ M.denote X \ M.denote Z, G.owner v = α →
    ∀ w ∈ M.denote Z, w ∉ M.denote todo → ¬ G.edge v w
  hclosed_opp : ∀ v ∈ M.denote X \ M.denote Z, G.owner v ≠ α →
    ∃ w ∈ M.denote X, G.edge v w ∧ (w ∉ M.denote Z ∨ w ∈ M.denote todo)

private theorem FrontierInv.init {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    {X U : S} {α : Player} (hX : M.Valid X) (hU : M.Valid U)
    (hsub : G.IsSubgame (M.denote X)) (hUX : M.denote U ⊆ M.denote X) :
    FrontierInv M X α U U U (O.diff X U) [U] where
  hZ := hU
  htodo := hU
  hout := M.diff_valid X U hX hU
  hlayers := by simp [hU]
  htodo_sub := Set.Subset.rfl
  hout_eq := M.diff_denote X U hX hU
  hinv := LayerInv.init hUX
  hclosed_α := fun _ _ _ _ hw hnot => absurd hw hnot
  hclosed_opp := fun v hv _ => by
    obtain ⟨w, hwX, he⟩ := hsub v hv.1
    exact ⟨w, hwX, he, by tauto⟩

private theorem FrontierInv.finish {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    {X U Z todo outside : S} {α : Player} {layers : List S}
    (h : FrontierInv M X α U Z todo outside layers) (hempty : O.isEmpty todo = true) :
    M.Valid Z ∧ (∀ L ∈ layers, M.Valid L) ∧
      M.denote Z = G.attr (M.denote X) α (M.denote U) ∧
      G.AttrLayers (M.denote X) α (M.denote U) (layers.map M.denote) := by
  have htodo_e : M.denote todo = ∅ := (M.isEmpty_iff h.htodo).mp hempty
  have hα : ∀ v ∈ M.denote X \ M.denote Z, G.owner v = α → ∀ w ∈ M.denote Z, ¬ G.edge v w := by
    intro v hv ho w hw
    exact h.hclosed_α v hv ho w hw (by rw [htodo_e]; exact Set.notMem_empty w)
  have hopp : ∀ v ∈ M.denote X \ M.denote Z, G.owner v ≠ α →
      ∃ w ∈ M.denote X \ M.denote Z, G.edge v w := by
    intro v hv ho
    obtain ⟨w, hwX, he, hwZ | hwt⟩ := h.hclosed_opp v hv ho
    · exact ⟨w, ⟨hwX, hwZ⟩, he⟩
    · rw [htodo_e] at hwt
      exact absurd hwt (Set.notMem_empty w)
  obtain ⟨hZeq, hlayers⟩ := h.hinv.toAttr_and_attrLayers hα hopp
  exact ⟨h.hZ, h.hlayers, hZeq, hlayers⟩

private theorem attrFrontier_correct_base {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    (X : S) (α : Player) (U : S)
    (hX : M.Valid X) (hU : M.Valid U) (hsub : G.IsSubgame (M.denote X))
    (hUX : M.denote U ⊆ M.denote X) :
    let res := attrFrontier O X α U O.empty
    M.Valid res.1 ∧ (∀ L ∈ res.2, M.Valid L) ∧
      M.denote res.1 = G.attr (M.denote X) α (M.denote U) ∧
      G.AttrLayers (M.denote X) α (M.denote U) (res.2.map M.denote) := by
  unfold attrFrontier
  dsimp only [Id.run_bind, Id.run_pure]
  let measure : S × S × S × List S → ℕ :=
    fun s => (M.denote s.2.2.1).ncard + if O.isEmpty s.2.1 then 0 else 1
  refine MercLib.Util.whileInduction _
    (InvImage.wf measure Nat.lt_wfRel.wf)
    (fun s => FrontierInv M X α U s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => M.Valid s.1 ∧ (∀ L ∈ s.2.2.2, M.Valid L) ∧
      M.denote s.1 = G.attr (M.denote X) α (M.denote U) ∧
      G.AttrLayers (M.denote X) α (M.denote U) (s.2.2.2.map M.denote))
    ?_ (U, U, O.diff X U, [U]) (FrontierInv.init M hX hU hsub hUX)
  rintro ⟨Z, todo, outside, layers⟩ hi
  by_cases hne : O.isEmpty todo = false
  · simp only [hne, Bool.not_false, ↓reduceIte]
    obtain ⟨hpred_v, hpred_d⟩ :=
      M.controlPredecessors_spec α hi.htodo hi.hout hi.hout
    set pred := controlPredecessors O α todo outside outside O.empty
    set todo' := O.diff pred Z
    have htodo'_v : M.Valid todo' := M.diff_valid pred Z hpred_v hi.hZ
    have hpred_sub_out : M.denote pred ⊆ M.denote outside := by
      rw [hpred_d]
      intro x hx
      exact hx.1
    have htodo'_d : M.denote todo' = M.denote pred := by
      rw [M.diff_denote pred Z hpred_v hi.hZ]
      ext x
      simp only [Set.mem_sdiff]
      constructor
      · exact fun hx => hx.1
      · intro hx
        have hxout := hpred_sub_out hx
        rw [hi.hout_eq] at hxout
        exact ⟨hx, hxout.2⟩
    have hZ'_v : M.Valid (O.union Z todo') := M.union_valid Z todo' hi.hZ htodo'_v
    have hZ'_d : M.denote (O.union Z todo') = M.denote Z ∪ M.denote todo' :=
      M.union_denote Z todo' hi.hZ htodo'_v
    have hout'_v : M.Valid (O.diff outside todo') := M.diff_valid outside todo' hi.hout htodo'_v
    have hout'_d : M.denote (O.diff outside todo') = M.denote X \ M.denote (O.union Z todo') := by
      rw [M.diff_denote outside todo' hi.hout htodo'_v, hi.hout_eq, hZ'_d]
      ext x
      simp only [Set.mem_sdiff, Set.mem_union]
      tauto
    have hclosed_α' : ∀ v ∈ M.denote X \ M.denote (O.union Z todo'), G.owner v = α →
        ∀ w ∈ M.denote (O.union Z todo'), w ∉ M.denote todo' → ¬ G.edge v w := by
      intro v hv ho w hw hwt' he
      rw [hZ'_d] at hv hw
      have hvZ : v ∈ M.denote X \ M.denote Z := ⟨hv.1, fun h => hv.2 (Or.inl h)⟩
      have hwZ : w ∈ M.denote Z := hw.resolve_right hwt'
      by_cases hwt : w ∈ M.denote todo
      · apply hv.2
        right
        rw [htodo'_d, hpred_d]
        exact ⟨by rw [hi.hout_eq]; exact hvZ, Or.inl ⟨ho, w, hwt, he⟩⟩
      · exact hi.hclosed_α v hvZ ho w hwZ hwt he
    have hclosed_opp' : ∀ v ∈ M.denote X \ M.denote (O.union Z todo'), G.owner v ≠ α →
        ∃ w ∈ M.denote X, G.edge v w ∧
          (w ∉ M.denote (O.union Z todo') ∨ w ∈ M.denote todo') := by
      intro v hv ho
      rw [hZ'_d] at hv
      have hvZ : v ∈ M.denote X \ M.denote Z := ⟨hv.1, fun h => hv.2 (Or.inl h)⟩
      by_contra hno
      push Not at hno
      have hno_out : ∀ y ∈ M.denote outside, ¬ G.edge v y := by
        intro y hy he
        rw [hi.hout_eq] at hy
        obtain ⟨hyZ', hyt'⟩ := hno y hy.1 he
        rw [hZ'_d] at hyZ'
        exact hy.2 (hyZ'.resolve_right hyt')
      obtain ⟨w, hwX, he, hwZ | hwt⟩ := hi.hclosed_opp v hvZ ho
      · exact hno_out w (by rw [hi.hout_eq]; exact ⟨hwX, hwZ⟩) he
      · apply hv.2
        right
        rw [htodo'_d, hpred_d]
        exact ⟨by rw [hi.hout_eq]; exact hvZ, Or.inr ⟨ho, ⟨w, hwt, he⟩, hno_out⟩⟩
    by_cases ht' : O.isEmpty todo' = false
    · simp only [ht', Bool.not_false, ↓reduceIte, Id.run_pure]
      refine ⟨{
        hZ := hZ'_v
        htodo := htodo'_v
        hout := hout'_v
        hlayers := fun L hL => by
          rcases List.mem_append.mp hL with hL | hL
          · exact hi.hlayers L hL
          · simp only [List.mem_singleton] at hL
            exact hL ▸ htodo'_v
        htodo_sub := by rw [hZ'_d]; exact Set.subset_union_right
        hout_eq := hout'_d
        hinv := by
          rw [List.map_append, List.map_singleton, hZ'_d]
          refine hi.hinv.snoc ?_ ?_ ?_
          · rw [htodo'_d]
            intro x hx
            have hxout := hpred_sub_out hx
            rw [hi.hout_eq] at hxout
            exact hxout.1
          · rw [Set.disjoint_left]
            intro x hxZ hxt'
            rw [htodo'_d] at hxt'
            have hxout := hpred_sub_out hxt'
            rw [hi.hout_eq] at hxout
            exact hxout.2 hxZ
          · intro v hv
            rw [htodo'_d, hpred_d] at hv
            rcases hv.2 with ⟨ho, w, hwt, he⟩ | ⟨ho, -, hall⟩
            · exact ⟨fun _ => ⟨w, hi.htodo_sub hwt, he⟩, fun hne => absurd ho hne⟩
            · refine ⟨fun h => absurd h ho, fun _ w hwX he => ?_⟩
              by_contra hwZ
              exact hall w (by rw [hi.hout_eq]; exact ⟨hwX, hwZ⟩) he
        hclosed_α := hclosed_α'
        hclosed_opp := hclosed_opp' }, ?_⟩
      change measure _ < measure _
      dsimp only [measure]
      simp only [hne, ht', Bool.false_eq_true, ↓reduceIte]
      have hlt : (M.denote (O.diff outside todo')).ncard < (M.denote outside).ncard := by
        rw [M.diff_denote outside todo' hi.hout htodo'_v]
        exact ncard_sdiff_lt_of_nonempty (M.denote_finite outside hi.hout)
          (htodo'_d ▸ hpred_sub_out) ((M.isEmpty_false_iff htodo'_v).mp ht')
      omega
    · have ht'_t : O.isEmpty todo' = true := Bool.eq_true_of_not_eq_false ht'
      simp only [ht'_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      have ht'_e : M.denote todo' = ∅ := (M.isEmpty_iff htodo'_v).mp ht'_t
      refine ⟨{
        hZ := hZ'_v
        htodo := htodo'_v
        hout := hout'_v
        hlayers := hi.hlayers
        htodo_sub := by rw [hZ'_d]; exact Set.subset_union_right
        hout_eq := hout'_d
        hinv := by
          rw [hZ'_d, ht'_e, Set.union_empty]
          exact hi.hinv
        hclosed_α := hclosed_α'
        hclosed_opp := hclosed_opp' }, ?_⟩
      change measure _ < measure _
      dsimp only [measure]
      simp only [hne, ht'_t, Bool.false_eq_true, ↓reduceIte]
      rw [M.diff_denote outside todo' hi.hout htodo'_v, ht'_e, Set.sdiff_empty]
      omega
  · have hne_t : O.isEmpty todo = true := Bool.eq_true_of_not_eq_false hne
    simp only [hne_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    exact hi.finish M hne_t

theorem attrFrontierCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (X : S) (α : Player) (U : S) : AttrFrontierCorrect G O M X α U :=
  attrFrontier_correct_base M.toBase X α U

private structure ChainingInnerInv {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    (X : S) (α : Player) (U Z₀ todo₀ : S)
    (Z outside : S) (layers : List S) (frontier : S) : Prop where
  hZ : M.Valid Z
  hout : M.Valid outside
  hlayers : ∀ L ∈ layers, M.Valid L
  hfront : M.Valid frontier
  hZ₀_sub : M.denote Z₀ ⊆ M.denote Z
  hfront_eq : M.denote frontier = M.denote todo₀ ∪ (M.denote Z \ M.denote Z₀)
  hout_eq : M.denote outside = M.denote X \ M.denote Z
  hinv : LayerInv G (M.denote X) α (M.denote U) (M.denote Z) (layers.map M.denote)

private theorem attrChaining_correct_base {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    (X : S) (α : Player) (U : S)
    (hX : M.Valid X) (hU : M.Valid U) (hsub : G.IsSubgame (M.denote X))
    (hUX : M.denote U ⊆ M.denote X) :
    let res := attrChaining O X α U O.empty
    M.Valid res.1 ∧ (∀ L ∈ res.2, M.Valid L) ∧
      M.denote res.1 = G.attr (M.denote X) α (M.denote U) ∧
      G.AttrLayers (M.denote X) α (M.denote U) (res.2.map M.denote) := by
  unfold attrChaining
  dsimp only [Id.run_bind, Id.run_pure]
  let measure : S × S × S × List S → ℕ :=
    fun s => (M.denote s.2.2.1).ncard + if O.isEmpty s.2.1 then 0 else 1
  refine MercLib.Util.whileInduction _
    (InvImage.wf measure Nat.lt_wfRel.wf)
    (fun s => FrontierInv M X α U s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => M.Valid s.1 ∧ (∀ L ∈ s.2.2.2, M.Valid L) ∧
      M.denote s.1 = G.attr (M.denote X) α (M.denote U) ∧
      G.AttrLayers (M.denote X) α (M.denote U) (s.2.2.2.map M.denote))
    ?_ (U, U, O.diff X U, [U]) (FrontierInv.init M hX hU hsub hUX)
  rintro ⟨Z₀, todo₀, outside₀, layers₀⟩ hi
  by_cases hne : O.isEmpty todo₀ = false
  · simp only [hne, Bool.not_false, ↓reduceIte, Id.run_bind]
    -- Inner `for g` pass over transition groups for α-predecessors
    let innerBody : Fin O.numGroups → (S × S × List S × S) → Id (ForInStep (S × S × List S × S)) :=
      fun g r =>
        let added := O.preGroup g (O.inter r.2.1 (O.playerSet α)) r.2.2.2
        if (!O.isEmpty added) = true then
          pure (ForInStep.yield
            (O.union r.1 added, O.diff r.2.1 added, r.2.2.1 ++ [added], O.union r.2.2.2 added))
        else
          pure (ForInStep.yield r)
    have hinner_init : ChainingInnerInv M X α U Z₀ todo₀ Z₀ outside₀ layers₀ todo₀ :=
      { hZ := hi.hZ
        hout := hi.hout
        hlayers := hi.hlayers
        hfront := hi.htodo
        hZ₀_sub := Set.Subset.rfl
        hfront_eq := by simp
        hout_eq := hi.hout_eq
        hinv := hi.hinv }
    have hinner_step : ∀ (g : Fin O.numGroups) (r : S × S × List S × S),
        ChainingInnerInv M X α U Z₀ todo₀ r.1 r.2.1 r.2.2.1 r.2.2.2 →
        let r' := (innerBody g r).run.value
        ChainingInnerInv M X α U Z₀ todo₀ r'.1 r'.2.1 r'.2.2.1 r'.2.2.2 ∧
        M.denote r'.2.1 ⊆ M.denote r.2.1 ∧
        (∀ v ∈ M.denote r'.2.1, G.owner v = α → ∀ w ∈ M.denote todo₀, ¬ M.groupEdge g v w) := by
      rintro g ⟨Z, outside, layers, frontier⟩ hci
      dsimp only [innerBody]
      have hαC_v : M.Valid (O.inter outside (O.playerSet α)) :=
        M.inter_valid outside _ hci.hout (M.playerSet_valid α)
      have hadd_v : M.Valid (O.preGroup g (O.inter outside (O.playerSet α)) frontier) :=
        M.preGroup_valid g _ frontier hαC_v hci.hfront
      have hadd_d : M.denote (O.preGroup g (O.inter outside (O.playerSet α)) frontier) =
          {x ∈ M.denote outside | G.owner x = α ∧ ∃ y ∈ M.denote frontier, M.groupEdge g x y} := by
        rw [M.preGroup_denote g _ frontier hαC_v hci.hfront,
          M.inter_denote outside _ hci.hout (M.playerSet_valid α), M.playerSet_denote α]
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        tauto
      set added := O.preGroup g (O.inter outside (O.playerSet α)) frontier
      have hadd_sub_out : M.denote added ⊆ M.denote outside := by
        rw [hadd_d]
        intro x hx
        exact hx.1
      have hfront_sub_Z : M.denote frontier ⊆ M.denote Z := by
        rw [hci.hfront_eq]
        exact Set.union_subset (Set.Subset.trans hi.htodo_sub hci.hZ₀_sub) Set.sdiff_subset
      have htodo_sub_front : M.denote todo₀ ⊆ M.denote frontier := by
        rw [hci.hfront_eq]
        exact Set.subset_union_left
      by_cases ha : O.isEmpty added = false
      · simp only [ha, Bool.not_false, ↓reduceIte, Id.run_pure, ForInStep.value]
        have hZ'_v : M.Valid (O.union Z added) := M.union_valid Z added hci.hZ hadd_v
        have hZ'_d : M.denote (O.union Z added) = M.denote Z ∪ M.denote added :=
          M.union_denote Z added hci.hZ hadd_v
        have hout'_v : M.Valid (O.diff outside added) := M.diff_valid outside added hci.hout hadd_v
        have hout'_d : M.denote (O.diff outside added) = M.denote outside \ M.denote added :=
          M.diff_denote outside added hci.hout hadd_v
        have hfr'_v : M.Valid (O.union frontier added) :=
          M.union_valid frontier added hci.hfront hadd_v
        have hfr'_d : M.denote (O.union frontier added) = M.denote frontier ∪ M.denote added :=
          M.union_denote frontier added hci.hfront hadd_v
        have hdisj_Z : Disjoint (M.denote Z) (M.denote added) := by
          rw [Set.disjoint_left]
          intro x hxZ hxa
          have hxout := hadd_sub_out hxa
          rw [hci.hout_eq] at hxout
          exact hxout.2 hxZ
        refine ⟨{
          hZ := hZ'_v
          hout := hout'_v
          hlayers := fun L hL => by
            rcases List.mem_append.mp hL with hL | hL
            · exact hci.hlayers L hL
            · simp only [List.mem_singleton] at hL
              exact hL ▸ hadd_v
          hfront := hfr'_v
          hZ₀_sub := Set.Subset.trans hci.hZ₀_sub (by rw [hZ'_d]; exact Set.subset_union_left)
          hfront_eq := by
            rw [hfr'_d, hci.hfront_eq, hZ'_d]
            ext x
            simp only [Set.mem_union, Set.mem_sdiff]
            constructor
            · rintro ((hx | ⟨hxZ, hxZ₀⟩) | hxa)
              · exact Or.inl hx
              · exact Or.inr ⟨Or.inl hxZ, hxZ₀⟩
              · exact Or.inr ⟨Or.inr hxa, fun hxZ₀ =>
                  Set.disjoint_left.mp hdisj_Z (hci.hZ₀_sub hxZ₀) hxa⟩
            · rintro (hx | ⟨hxZ | hxa, hxZ₀⟩)
              · exact Or.inl (Or.inl hx)
              · exact Or.inl (Or.inr ⟨hxZ, hxZ₀⟩)
              · exact Or.inr hxa
          hout_eq := by
            rw [hout'_d, hci.hout_eq, hZ'_d]
            ext x
            simp only [Set.mem_sdiff, Set.mem_union]
            tauto
          hinv := by
            rw [List.map_append, List.map_singleton, hZ'_d]
            refine hci.hinv.snoc ?_ hdisj_Z ?_
            · intro x hxa
              have hxout := hadd_sub_out hxa
              rw [hci.hout_eq] at hxout
              exact hxout.1
            · intro v hv
              rw [hadd_d] at hv
              obtain ⟨-, ho, w, hwf, hge⟩ := hv
              exact ⟨fun _ => ⟨w, hfront_sub_Z hwf, (M.edge_eq v w).mpr ⟨g, hge⟩⟩,
                fun hne => absurd ho hne⟩ }, ?_, ?_⟩
        · rw [hout'_d]
          exact Set.sdiff_subset
        · intro v hv ho w hwt hge
          rw [hout'_d] at hv
          exact hv.2 (by rw [hadd_d]; exact ⟨hv.1, ho, w, htodo_sub_front hwt, hge⟩)
      · have ha_t : O.isEmpty added = true := Bool.eq_true_of_not_eq_false ha
        have ha_e : M.denote added = ∅ := (M.isEmpty_iff hadd_v).mp ha_t
        simp only [ha_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure, ForInStep.value]
        refine ⟨hci, Set.Subset.rfl, fun v hv ho w hwt hge => ?_⟩
        have hmem : v ∈ M.denote added := by
          rw [hadd_d]
          exact ⟨hv, ho, w, htodo_sub_front hwt, hge⟩
        rw [ha_e] at hmem
        exact Set.notMem_empty v hmem
    have hinner_hy : ∀ g r, (innerBody g r).run = .yield (innerBody g r).run.value := by
      intro g r
      dsimp only [innerBody]
      split_ifs <;> rfl
    have hinner_inv := MercLib.Util.forInList_induction innerBody
      (fun r => ChainingInnerInv M X α U Z₀ todo₀ r.1 r.2.1 r.2.2.1 r.2.2.2)
      (fun g r hci => (hinner_step g r hci).1)
      (List.finRange O.numGroups) (Z₀, outside₀, layers₀, todo₀) hinner_init
    have hinner_mem := (MercLib.Util.forInList_mem_induction innerBody
      (fun r => ChainingInnerInv M X α U Z₀ todo₀ r.1 r.2.1 r.2.2.1 r.2.2.2)
      (fun r r' => M.denote r'.2.1 ⊆ M.denote r.2.1)
      (fun g r => ∀ v ∈ M.denote r.2.1, G.owner v = α → ∀ w ∈ M.denote todo₀, ¬ M.groupEdge g v w)
      hinner_hy
      (fun g r hci => ⟨(hinner_step g r hci).1, (hinner_step g r hci).2.1⟩)
      (fun g r hci => (hinner_step g r hci).2.2)
      (fun g r r' hQ hext v hv ho w hwt => hQ v (hext hv) ho w hwt)
      (List.finRange O.numGroups) (Z₀, outside₀, layers₀, todo₀) hinner_init).2
    have hno_edge_todo : ∀ v ∈ M.denote (forIn (m := Id) (List.finRange O.numGroups)
        (Z₀, outside₀, layers₀, todo₀) innerBody).run.2.1,
        G.owner v = α → ∀ w ∈ M.denote todo₀, ¬ G.edge v w := by
      intro v hv ho w hwt he
      obtain ⟨g, hge⟩ := (M.edge_eq v w).mp he
      exact hinner_mem g (List.mem_finRange g) v hv ho w hwt hge
    -- Name the result of the inner `for` loop
    set res₁ := (forIn (m := Id) (List.finRange O.numGroups)
      (Z₀, outside₀, layers₀, todo₀) innerBody).run
    set Z₁ := res₁.1
    set outside₁ := res₁.2.1
    set layers₁ := res₁.2.2.1
    set frontier₁ := res₁.2.2.2
    -- Forced opponent step
    have hoI : M.Valid (O.inter outside₁ (O.playerSet α.opp)) :=
      M.inter_valid outside₁ _ hinner_inv.hout (M.playerSet_valid α.opp)
    have hoC : M.Valid (O.diff (O.inter outside₁ (O.playerSet α.opp)) O.empty) :=
      M.diff_valid _ _ hoI M.empty_valid
    obtain ⟨hf0_v, hf0_d⟩ := M.pre_spec hoC hinner_inv.hfront
    obtain ⟨hf_v, hf_d⟩ := M.filterForced_forIn_spec hf0_v hinner_inv.hout
    set forced := (forIn (m := Id) (List.finRange O.numGroups)
      (O.pre (O.diff (O.inter outside₁ (O.playerSet α.opp)) O.empty) frontier₁)
      (fun g r => pure (ForInStep.yield (O.diff r (O.preGroup g r outside₁))))).run
    have hforced_d : M.denote forced =
        {x ∈ M.denote outside₁ | G.owner x ≠ α ∧
          (∃ y ∈ M.denote frontier₁, G.edge x y) ∧
          ∀ y ∈ M.denote outside₁, ¬ G.edge x y} := by
      rw [hf_d, hf0_d, M.diff_denote _ _ hoI M.empty_valid, M.empty_denote,
        M.inter_denote _ _ hinner_inv.hout (M.playerSet_valid α.opp),
        M.playerSet_denote α.opp]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff,
        Set.mem_empty_iff_false, not_false_eq_true, and_true, player_eq_opp_iff]
      grind
    have hforced_sub_out₁ : M.denote forced ⊆ M.denote outside₁ := by
      rw [hforced_d]
      intro x hx
      exact hx.1
    have hdisj_Z₁_f : Disjoint (M.denote Z₁) (M.denote forced) := by
      rw [Set.disjoint_left]
      intro x hxZ₁ hxf
      have hxout := hforced_sub_out₁ hxf
      rw [hinner_inv.hout_eq] at hxout
      exact hxout.2 hxZ₁
    -- Helper proving the outer step invariant + termination given (Z₂, outside₂, layers₂, frontier₂)
    have hfinish_step : ∀ (Z₂ outside₂ : S) (layers₂ : List S) (frontier₂ : S),
        M.Valid Z₂ → M.Valid outside₂ → (∀ L ∈ layers₂, M.Valid L) → M.Valid frontier₂ →
        M.denote Z₂ = M.denote Z₁ ∪ M.denote forced →
        M.denote outside₂ = M.denote X \ M.denote Z₂ →
        M.denote frontier₂ = M.denote frontier₁ ∪ M.denote forced →
        LayerInv G (M.denote X) α (M.denote U) (M.denote Z₂) (layers₂.map M.denote) →
        FrontierInv M X α U Z₂ (O.diff frontier₂ todo₀) outside₂ layers₂ ∧
          measure (Z₂, O.diff frontier₂ todo₀, outside₂, layers₂) <
            measure (Z₀, todo₀, outside₀, layers₀) := by
      intro Z₂ outside₂ layers₂ frontier₂ hZ₂_v hout₂_v hl₂_v hfr₂_v hZ₂_d hout₂_d hfr₂_d hlinv₂
      have htodo₁_v : M.Valid (O.diff frontier₂ todo₀) := M.diff_valid frontier₂ todo₀ hfr₂_v hi.htodo
      have hZ₀_sub_Z₂ : M.denote Z₀ ⊆ M.denote Z₂ :=
        Set.Subset.trans hinner_inv.hZ₀_sub (by rw [hZ₂_d]; exact Set.subset_union_left)
      have htodo₁_d : M.denote (O.diff frontier₂ todo₀) = M.denote Z₂ \ M.denote Z₀ := by
        rw [M.diff_denote frontier₂ todo₀ hfr₂_v hi.htodo, hfr₂_d, hinner_inv.hfront_eq, hZ₂_d]
        ext x
        simp only [Set.mem_sdiff, Set.mem_union]
        constructor
        · rintro ⟨(hxt | ⟨hxZ₁, hxZ₀⟩) | hxf, hnt⟩
          · exact absurd hxt hnt
          · exact ⟨Or.inl hxZ₁, hxZ₀⟩
          · exact ⟨Or.inr hxf, fun hxZ₀ =>
              Set.disjoint_left.mp hdisj_Z₁_f (hinner_inv.hZ₀_sub hxZ₀) hxf⟩
        · rintro ⟨hxZ₁ | hxf, hxZ₀⟩
          · exact ⟨Or.inl (Or.inr ⟨hxZ₁, hxZ₀⟩), fun hxt => hxZ₀ (hi.htodo_sub hxt)⟩
          · exact ⟨Or.inr hxf, fun hxt => hxZ₀ (hi.htodo_sub hxt)⟩
      have hclosed_α' : ∀ v ∈ M.denote X \ M.denote Z₂, G.owner v = α →
          ∀ w ∈ M.denote Z₂, w ∉ M.denote (O.diff frontier₂ todo₀) → ¬ G.edge v w := by
        intro v hv ho w hw hnt₁ he
        rw [htodo₁_d] at hnt₁
        have hwZ₀ : w ∈ M.denote Z₀ := by
          by_contra h
          exact hnt₁ ⟨hw, h⟩
        have hv_out₁ : v ∈ M.denote outside₁ := by
          rw [hinner_inv.hout_eq]
          exact ⟨hv.1, fun h => hv.2 (by rw [hZ₂_d]; exact Or.inl h)⟩
        by_cases hwt : w ∈ M.denote todo₀
        · exact hno_edge_todo v hv_out₁ ho w hwt he
        · exact hi.hclosed_α v ⟨hv.1, fun h => hv.2 (hZ₀_sub_Z₂ h)⟩ ho w hwZ₀ hwt he
      have hclosed_opp' : ∀ v ∈ M.denote X \ M.denote Z₂, G.owner v ≠ α →
          ∃ w ∈ M.denote X, G.edge v w ∧
            (w ∉ M.denote Z₂ ∨ w ∈ M.denote (O.diff frontier₂ todo₀)) := by
        intro v hv ho
        by_contra hno
        push Not at hno
        have hno_out₁ : ∀ y ∈ M.denote outside₁, ¬ G.edge v y := by
          intro y hy he
          rw [hinner_inv.hout_eq] at hy
          obtain ⟨hyZ₂, hyt₁⟩ := hno y hy.1 he
          rw [htodo₁_d] at hyt₁
          have hyZ₀ : y ∈ M.denote Z₀ := by
            by_contra h
            exact hyt₁ ⟨hyZ₂, h⟩
          exact hy.2 (hinner_inv.hZ₀_sub hyZ₀)
        have hvZ₀ : v ∈ M.denote X \ M.denote Z₀ := ⟨hv.1, fun h => hv.2 (hZ₀_sub_Z₂ h)⟩
        obtain ⟨w, hwX, he, hwZ₀ | hwt⟩ := hi.hclosed_opp v hvZ₀ ho
        · obtain ⟨hwZ₂, hwt₁⟩ := hno w hwX he
          rw [htodo₁_d] at hwt₁
          exact hwt₁ ⟨hwZ₂, hwZ₀⟩
        · have hv_out₁ : v ∈ M.denote outside₁ := by
            rw [hinner_inv.hout_eq]
            exact ⟨hv.1, fun h => hv.2 (by rw [hZ₂_d]; exact Or.inl h)⟩
          have hw_fr₁ : w ∈ M.denote frontier₁ := by
            rw [hinner_inv.hfront_eq]
            exact Or.inl hwt
          have hvf : v ∈ M.denote forced := by
            rw [hforced_d]
            exact ⟨hv_out₁, ho, ⟨w, hw_fr₁, he⟩, hno_out₁⟩
          exact hv.2 (by rw [hZ₂_d]; exact Or.inr hvf)
      refine ⟨{
        hZ := hZ₂_v
        htodo := htodo₁_v
        hout := hout₂_v
        hlayers := hl₂_v
        htodo_sub := by rw [htodo₁_d]; exact Set.sdiff_subset
        hout_eq := hout₂_d
        hinv := hlinv₂
        hclosed_α := hclosed_α'
        hclosed_opp := hclosed_opp' }, ?_⟩
      dsimp only [measure]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hout₂_eq_sdiff : M.denote outside₂ = M.denote outside₀ \ M.denote (O.diff frontier₂ todo₀) := by
        rw [hout₂_d, hi.hout_eq, htodo₁_d]
        ext x
        simp only [Set.mem_sdiff]
        constructor
        · intro hx
          exact ⟨⟨hx.1, fun h => hx.2 (hZ₀_sub_Z₂ h)⟩, fun h => hx.2 h.1⟩
        · intro hx
          exact ⟨hx.1.1, fun h => hx.2 ⟨h, hx.1.2⟩⟩
      by_cases ht₁ : O.isEmpty (O.diff frontier₂ todo₀) = true
      · simp only [ht₁, ↓reduceIte]
        have hle : (M.denote outside₂).ncard ≤ (M.denote outside₀).ncard := by
          rw [hout₂_eq_sdiff]
          exact Set.ncard_le_ncard Set.sdiff_subset (M.denote_finite outside₀ hi.hout)
        omega
      · have ht₁_f : O.isEmpty (O.diff frontier₂ todo₀) = false := Bool.eq_false_iff.mpr ht₁
        simp only [ht₁_f, Bool.false_eq_true, ↓reduceIte]
        have htodo₁_sub_out₀ : M.denote (O.diff frontier₂ todo₀) ⊆ M.denote outside₀ := by
          rw [htodo₁_d, hi.hout_eq]
          intro x hx
          exact ⟨hlinv₂.sub hx.1, hx.2⟩
        have hlt : (M.denote outside₂).ncard < (M.denote outside₀).ncard := by
          rw [hout₂_eq_sdiff]
          exact ncard_sdiff_lt_of_nonempty (M.denote_finite outside₀ hi.hout)
            htodo₁_sub_out₀ ((M.isEmpty_false_iff htodo₁_v).mp ht₁_f)
        omega
    by_cases hf_ne : O.isEmpty forced = false
    · simp only [hf_ne, Bool.not_false, ↓reduceIte]
      refine hfinish_step (O.union Z₁ forced) (O.diff outside₁ forced)
        (layers₁ ++ [forced]) (O.union frontier₁ forced)
        (M.union_valid Z₁ forced hinner_inv.hZ hf_v)
        (M.diff_valid outside₁ forced hinner_inv.hout hf_v)
        (fun L hL => by
          rcases List.mem_append.mp hL with hL | hL
          · exact hinner_inv.hlayers L hL
          · simp only [List.mem_singleton] at hL
            exact hL ▸ hf_v)
        (M.union_valid frontier₁ forced hinner_inv.hfront hf_v)
        (M.union_denote Z₁ forced hinner_inv.hZ hf_v)
        (by
          rw [M.diff_denote outside₁ forced hinner_inv.hout hf_v,
            M.union_denote Z₁ forced hinner_inv.hZ hf_v, hinner_inv.hout_eq]
          ext x
          simp only [Set.mem_sdiff, Set.mem_union]
          tauto)
        (M.union_denote frontier₁ forced hinner_inv.hfront hf_v)
        (by
          rw [List.map_append, List.map_singleton, M.union_denote Z₁ forced hinner_inv.hZ hf_v]
          refine hinner_inv.hinv.snoc ?_ hdisj_Z₁_f ?_
          · intro x hx
            have hxout := hforced_sub_out₁ hx
            rw [hinner_inv.hout_eq] at hxout
            exact hxout.1
          · intro v hv
            rw [hforced_d] at hv
            obtain ⟨-, ho, -, hall⟩ := hv
            refine ⟨fun h => absurd h ho, fun _ w hwX he => ?_⟩
            by_contra hwZ₁
            exact hall w (by rw [hinner_inv.hout_eq]; exact ⟨hwX, hwZ₁⟩) he)
    · have hf_t : O.isEmpty forced = true := Bool.eq_true_of_not_eq_false hf_ne
      have hf_e : M.denote forced = ∅ := (M.isEmpty_iff hf_v).mp hf_t
      simp only [hf_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine hfinish_step Z₁ outside₁ layers₁ frontier₁
        hinner_inv.hZ hinner_inv.hout hinner_inv.hlayers hinner_inv.hfront
        (by rw [hf_e, Set.union_empty])
        hinner_inv.hout_eq
        (by rw [hf_e, Set.union_empty])
        hinner_inv.hinv
  · have hne_t : O.isEmpty todo₀ = true := Bool.eq_true_of_not_eq_false hne
    simp only [hne_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    exact hi.finish M hne_t

theorem attrChainingCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (X : S) (α : Player) (U : S) : AttrChainingCorrect G O M X α U :=
  attrChaining_correct_base M.toBase X α U

/-! ### `chainLayers` over `BaseSetModel` -/

private structure ChainInv {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    (pulled frontier₀ remaining frontier : S) (layers : List S) : Prop where
  hrem : M.Valid remaining
  hfront : M.Valid frontier
  hlayers : ∀ L ∈ layers, M.Valid L
  hR_sub : M.denote remaining ⊆ M.denote pulled
  hunion : (⋃ i : Fin layers.length, M.denote layers[i]) = M.denote pulled \ M.denote remaining
  hpw : (layers.map M.denote).Pairwise Disjoint
  hF_sub : M.denote frontier ⊆ M.denote frontier₀ ∪ (M.denote pulled \ M.denote remaining)
  hstep : ∀ (i : ℕ) (hi : i < layers.length), ∀ v ∈ M.denote layers[i],
    ∃ w, G.edge v w ∧
      (w ∈ M.denote frontier₀ ∨ ∃ (j : ℕ) (hj : j < i),
        w ∈ M.denote (layers[j]'(Nat.lt_trans hj hi)))
  hno_old : ∀ v ∈ M.denote remaining,
    ∀ w ∈ M.denote frontier₀ ∪ (M.denote pulled \ M.denote remaining),
      w ∉ M.denote frontier → ¬ G.edge v w

private structure ChainInnerInv {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    (pulled frontier₀ R₀ F_in remaining frontier : S) (layers : List S) (added : S) : Prop where
  hrem : M.Valid remaining
  hfront : M.Valid frontier
  hlayers : ∀ L ∈ layers, M.Valid L
  hadded : M.Valid added
  hR_sub : M.denote remaining ⊆ M.denote R₀
  hadded_eq : M.denote added = M.denote R₀ \ M.denote remaining
  hunion : (⋃ i : Fin layers.length, M.denote layers[i]) = M.denote pulled \ M.denote remaining
  hpw : (layers.map M.denote).Pairwise Disjoint
  hFin_sub : M.denote F_in ⊆ M.denote frontier
  hF_sub : M.denote frontier ⊆ M.denote frontier₀ ∪ (M.denote pulled \ M.denote remaining)
  hstep : ∀ (i : ℕ) (hi : i < layers.length), ∀ v ∈ M.denote layers[i],
    ∃ w, G.edge v w ∧
      (w ∈ M.denote frontier₀ ∨ ∃ (j : ℕ) (hj : j < i),
        w ∈ M.denote (layers[j]'(Nat.lt_trans hj hi)))

private theorem chainLayers_correct_base {G : Game V} {O : SetOps S} (M : BaseSetModel V G O)
    (pulled frontier₀ : S) (hpulled : M.Valid pulled) (hfront₀ : M.Valid frontier₀)
    (hdisj₀ : Disjoint (M.denote pulled) (M.denote frontier₀))
    (hreach₀ : M.denote pulled ⊆ {x | G.PreReach (M.denote pulled) (M.denote frontier₀) x}) :
    let ls := chainLayers O pulled frontier₀
    (∀ L ∈ ls, M.Valid L) ∧
      (ls.map M.denote).Pairwise Disjoint ∧
      (⋃ i : Fin ls.length, M.denote ls[i]) = M.denote pulled ∧
      ∀ (i : ℕ) (hi : i < ls.length), ∀ v ∈ M.denote ls[i],
        ∃ w, G.edge v w ∧
          (w ∈ M.denote frontier₀ ∨ ∃ (j : ℕ) (hj : j < i),
            w ∈ M.denote (ls[j]'(Nat.lt_trans hj hi))) := by
  unfold chainLayers
  dsimp only [Id.run_bind, Id.run_pure]
  let measure : S × S × List S → ℕ := fun s => (M.denote s.1).ncard
  have hinit : ChainInv M pulled frontier₀ pulled frontier₀ [] :=
    { hrem := hpulled
      hfront := hfront₀
      hlayers := by simp
      hR_sub := Set.Subset.rfl
      hunion := by ext x; simp
      hpw := List.Pairwise.nil
      hF_sub := Set.subset_union_left
      hstep := fun i hi => by simp at hi
      hno_old := fun _ _ w hw hnf => by
        rw [Set.sdiff_self, Set.union_empty] at hw
        exact absurd hw hnf }
  refine MercLib.Util.whileInduction _
    (InvImage.wf measure Nat.lt_wfRel.wf)
    (fun s => ChainInv M pulled frontier₀ s.1 s.2.1 s.2.2)
    (fun s => (∀ L ∈ s.2.2, M.Valid L) ∧
      (s.2.2.map M.denote).Pairwise Disjoint ∧
      (⋃ i : Fin s.2.2.length, M.denote s.2.2[i]) = M.denote pulled ∧
      ∀ (i : ℕ) (hi : i < s.2.2.length), ∀ v ∈ M.denote s.2.2[i],
        ∃ w, G.edge v w ∧
          (w ∈ M.denote frontier₀ ∨ ∃ (j : ℕ) (hj : j < i),
            w ∈ M.denote (s.2.2[j]'(Nat.lt_trans hj hi))))
    ?_ (pulled, frontier₀, []) hinit
  rintro ⟨R₀, F_in, layers₀⟩ ci
  by_cases hne : O.isEmpty R₀ = false
  · simp only [hne, Bool.not_false, ↓reduceIte, Id.run_bind]
    let innerBody : Fin O.numGroups → (S × S × List S × S) → Id (ForInStep (S × S × List S × S)) :=
      fun g r =>
        let layer := O.preGroup g r.1 r.2.1
        if (!O.isEmpty layer) = true then
          pure (ForInStep.yield
            (O.diff r.1 layer, O.union r.2.1 layer, r.2.2.1 ++ [layer], O.union r.2.2.2 layer))
        else
          pure (ForInStep.yield r)
    have hinner_init : ChainInnerInv M pulled frontier₀ R₀ F_in R₀ F_in layers₀ O.empty :=
      { hrem := ci.hrem
        hfront := ci.hfront
        hlayers := ci.hlayers
        hadded := M.empty_valid
        hR_sub := Set.Subset.rfl
        hadded_eq := by rw [M.empty_denote, Set.sdiff_self]
        hunion := ci.hunion
        hpw := ci.hpw
        hFin_sub := Set.Subset.rfl
        hF_sub := ci.hF_sub
        hstep := ci.hstep }
    have hinner_step : ∀ (g : Fin O.numGroups) (r : S × S × List S × S),
        ChainInnerInv M pulled frontier₀ R₀ F_in r.1 r.2.1 r.2.2.1 r.2.2.2 →
        let r' := (innerBody g r).run.value
        ChainInnerInv M pulled frontier₀ R₀ F_in r'.1 r'.2.1 r'.2.2.1 r'.2.2.2 ∧
        M.denote r'.1 ⊆ M.denote r.1 ∧
        (∀ v ∈ M.denote r'.1, ∀ w ∈ M.denote F_in, ¬ M.groupEdge g v w) := by
      rintro g ⟨rem, front, layers, added⟩ cii
      dsimp only [innerBody]
      have hlay_v : M.Valid (O.preGroup g rem front) := M.preGroup_valid g rem front cii.hrem cii.hfront
      have hlay_d : M.denote (O.preGroup g rem front) =
          {x ∈ M.denote rem | ∃ y ∈ M.denote front, M.groupEdge g x y} :=
        M.preGroup_denote g rem front cii.hrem cii.hfront
      set layer := O.preGroup g rem front
      have hlay_sub_rem : M.denote layer ⊆ M.denote rem := by
        rw [hlay_d]
        intro x hx
        exact hx.1
      have hrem_sub_P : M.denote rem ⊆ M.denote pulled := Set.Subset.trans cii.hR_sub ci.hR_sub
      by_cases hl : O.isEmpty layer = false
      · simp only [hl, Bool.not_false, ↓reduceIte, Id.run_pure, ForInStep.value]
        have hrem'_v : M.Valid (O.diff rem layer) := M.diff_valid rem layer cii.hrem hlay_v
        have hrem'_d : M.denote (O.diff rem layer) = M.denote rem \ M.denote layer :=
          M.diff_denote rem layer cii.hrem hlay_v
        have hfr'_v : M.Valid (O.union front layer) := M.union_valid front layer cii.hfront hlay_v
        have hfr'_d : M.denote (O.union front layer) = M.denote front ∪ M.denote layer :=
          M.union_denote front layer cii.hfront hlay_v
        have hadd'_v : M.Valid (O.union added layer) := M.union_valid added layer cii.hadded hlay_v
        have hadd'_d : M.denote (O.union added layer) = M.denote added ∪ M.denote layer :=
          M.union_denote added layer cii.hadded hlay_v
        have hunion' : (⋃ i : Fin (layers ++ [layer]).length,
            M.denote (layers ++ [layer])[i]) = M.denote pulled \ M.denote (O.diff rem layer) := by
          rw [hrem'_d]
          ext x
          simp only [Set.mem_iUnion, Set.mem_sdiff, Fin.getElem_fin]
          constructor
          · rintro ⟨⟨i, hi⟩, hmem⟩
            dsimp only at hmem
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < layers.length
            · rw [List.getElem_append_left hlt] at hmem
              have hx : x ∈ M.denote pulled \ M.denote rem := by
                rw [← cii.hunion, Set.mem_iUnion]
                exact ⟨⟨i, hlt⟩, hmem⟩
              exact ⟨hx.1, fun h => hx.2 h.1⟩
            · have heq : i = layers.length := by omega
              subst heq
              rw [List.getElem_append_right (le_refl _)] at hmem
              simp only [Nat.sub_self, List.getElem_singleton] at hmem
              exact ⟨hrem_sub_P (hlay_sub_rem hmem), fun h => h.2 hmem⟩
          · rintro ⟨hxP, hxnr⟩
            by_cases hxr : x ∈ M.denote rem
            · have hxl : x ∈ M.denote layer := by
                by_contra h
                exact hxnr ⟨hxr, h⟩
              refine ⟨⟨layers.length, by simp⟩, ?_⟩
              dsimp only
              rw [List.getElem_append_right (le_refl _)]
              simpa using hxl
            · have hx : x ∈ ⋃ i : Fin layers.length, M.denote layers[i] := by
                rw [cii.hunion]
                exact ⟨hxP, hxr⟩
              rw [Set.mem_iUnion] at hx
              obtain ⟨⟨j, hj⟩, hmem⟩ := hx
              refine ⟨⟨j, by simp; omega⟩, ?_⟩
              dsimp only
              rw [List.getElem_append_left hj]
              exact hmem
        have hpw' : ((layers ++ [layer]).map M.denote).Pairwise Disjoint := by
          rw [List.map_append, List.map_singleton, List.pairwise_append]
          refine ⟨cii.hpw, List.pairwise_singleton _ _, fun A hA B hB => ?_⟩
          simp only [List.mem_singleton] at hB
          subst hB
          rw [List.mem_map] at hA
          obtain ⟨L, hL, rfl⟩ := hA
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL
          rw [Set.disjoint_left]
          intro x hxL hxl
          have hx : x ∈ M.denote pulled \ M.denote rem := by
            rw [← cii.hunion, Set.mem_iUnion]
            exact ⟨⟨j, hj⟩, hxL⟩
          exact hx.2 (hlay_sub_rem hxl)
        have hstep' : ∀ (i : ℕ) (hi : i < (layers ++ [layer]).length),
            ∀ v ∈ M.denote (layers ++ [layer])[i],
              ∃ w, G.edge v w ∧
                (w ∈ M.denote frontier₀ ∨ ∃ (j : ℕ) (hj : j < i),
                  w ∈ M.denote ((layers ++ [layer])[j]'(Nat.lt_trans hj hi))) := by
          intro i hi v hv
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < layers.length
          · rw [List.getElem_append_left hlt] at hv
            obtain ⟨w, he, hwF₀ | ⟨j, hj, hwj⟩⟩ := cii.hstep i hlt v hv
            · exact ⟨w, he, Or.inl hwF₀⟩
            · refine ⟨w, he, Or.inr ⟨j, hj, ?_⟩⟩
              rw [List.getElem_append_left (Nat.lt_trans hj hlt)]
              exact hwj
          · have heq : i = layers.length := by omega
            subst heq
            rw [List.getElem_append_right (le_refl _)] at hv
            simp only [Nat.sub_self, List.getElem_singleton] at hv
            rw [hlay_d] at hv
            obtain ⟨-, w, hwf, hge⟩ := hv
            refine ⟨w, (M.edge_eq v w).mpr ⟨g, hge⟩, ?_⟩
            rcases cii.hF_sub hwf with hwF₀ | hwDone
            · exact Or.inl hwF₀
            · rw [← cii.hunion, Set.mem_iUnion] at hwDone
              obtain ⟨⟨j, hj⟩, hwj⟩ := hwDone
              refine Or.inr ⟨j, hj, ?_⟩
              rw [List.getElem_append_left hj]
              exact hwj
        refine ⟨{
          hrem := hrem'_v
          hfront := hfr'_v
          hlayers := fun L hL => by
            rcases List.mem_append.mp hL with hL | hL
            · exact cii.hlayers L hL
            · simp only [List.mem_singleton] at hL
              exact hL ▸ hlay_v
          hadded := hadd'_v
          hR_sub := Set.Subset.trans (by rw [hrem'_d]; exact Set.sdiff_subset) cii.hR_sub
          hadded_eq := by
            rw [hadd'_d, cii.hadded_eq, hrem'_d]
            ext x
            simp only [Set.mem_union, Set.mem_sdiff]
            constructor
            · rintro (⟨hxR₀, hxnr⟩ | hxl)
              · exact ⟨hxR₀, fun h => hxnr h.1⟩
              · exact ⟨cii.hR_sub (hlay_sub_rem hxl), fun h => h.2 hxl⟩
            · rintro ⟨hxR₀, hxnr⟩
              by_cases hxr : x ∈ M.denote rem
              · exact Or.inr (by by_contra h; exact hxnr ⟨hxr, h⟩)
              · exact Or.inl ⟨hxR₀, hxr⟩
          hunion := hunion'
          hpw := hpw'
          hFin_sub := Set.Subset.trans cii.hFin_sub (by rw [hfr'_d]; exact Set.subset_union_left)
          hF_sub := by
            rw [hfr'_d, hrem'_d]
            intro x hx
            rcases hx with hxf | hxl
            · rcases cii.hF_sub hxf with hxF₀ | ⟨hxP, hxnr⟩
              · exact Or.inl hxF₀
              · exact Or.inr ⟨hxP, fun h => hxnr h.1⟩
            · exact Or.inr ⟨hrem_sub_P (hlay_sub_rem hxl), fun h => h.2 hxl⟩
          hstep := hstep' }, ?_, ?_⟩
        · rw [hrem'_d]
          exact Set.sdiff_subset
        · intro v hv w hwF hge
          rw [hrem'_d] at hv
          exact hv.2 (by rw [hlay_d]; exact ⟨hv.1, w, cii.hFin_sub hwF, hge⟩)
      · have hl_t : O.isEmpty layer = true := Bool.eq_true_of_not_eq_false hl
        have hl_e : M.denote layer = ∅ := (M.isEmpty_iff hlay_v).mp hl_t
        simp only [hl_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure, ForInStep.value]
        refine ⟨cii, Set.Subset.rfl, fun v hv w hwF hge => ?_⟩
        have hmem : v ∈ M.denote layer := by
          rw [hlay_d]
          exact ⟨hv, w, cii.hFin_sub hwF, hge⟩
        rw [hl_e] at hmem
        exact Set.notMem_empty v hmem
    have hinner_hy : ∀ g r, (innerBody g r).run = .yield (innerBody g r).run.value := by
      intro g r
      dsimp only [innerBody]
      split_ifs <;> rfl
    have hinner_inv := MercLib.Util.forInList_induction innerBody
      (fun r => ChainInnerInv M pulled frontier₀ R₀ F_in r.1 r.2.1 r.2.2.1 r.2.2.2)
      (fun g r cii => (hinner_step g r cii).1)
      (List.finRange O.numGroups) (R₀, F_in, layers₀, O.empty) hinner_init
    have hinner_mem := (MercLib.Util.forInList_mem_induction innerBody
      (fun r => ChainInnerInv M pulled frontier₀ R₀ F_in r.1 r.2.1 r.2.2.1 r.2.2.2)
      (fun r r' => M.denote r'.1 ⊆ M.denote r.1)
      (fun g r => ∀ v ∈ M.denote r.1, ∀ w ∈ M.denote F_in, ¬ M.groupEdge g v w)
      hinner_hy
      (fun g r cii => ⟨(hinner_step g r cii).1, (hinner_step g r cii).2.1⟩)
      (fun g r cii => (hinner_step g r cii).2.2)
      (fun g r r' hQ hext v hv w hw => hQ v (hext hv) w hw)
      (List.finRange O.numGroups) (R₀, F_in, layers₀, O.empty) hinner_init).2
    set res₁ := (forIn (m := Id) (List.finRange O.numGroups)
      (R₀, F_in, layers₀, O.empty) innerBody).run
    set R₁ := res₁.1
    set layers₁ := res₁.2.2.1
    set added₁ := res₁.2.2.2
    have hno_old₁ : ∀ v ∈ M.denote R₁,
        ∀ w ∈ M.denote frontier₀ ∪ (M.denote pulled \ M.denote R₀), ¬ G.edge v w := by
      intro v hv w hw he
      by_cases hwF : w ∈ M.denote F_in
      · obtain ⟨g, hge⟩ := (M.edge_eq v w).mp he
        exact hinner_mem g (List.mem_finRange g) v hv w hwF hge
      · exact ci.hno_old v (hinner_inv.hR_sub hv) w hw hwF he
    by_cases ha : O.isEmpty added₁ = true
    · -- Contradiction: R₀ is nonempty, every vertex of R₀ reaches frontier₀ inside pulled,
      -- yet added₁ = ∅ implies R₁ = R₀ has no edge into frontier₀ ∪ (pulled \ R₀).
      exfalso
      have ha_e : M.denote added₁ = ∅ := (M.isEmpty_iff hinner_inv.hadded).mp ha
      have hR_eq : M.denote R₁ = M.denote R₀ := by
        refine Set.Subset.antisymm hinner_inv.hR_sub fun x hx => ?_
        by_contra hxn
        have hmem : x ∈ M.denote added₁ := by
          rw [hinner_inv.hadded_eq]
          exact ⟨hx, hxn⟩
        rw [ha_e] at hmem
        exact Set.notMem_empty x hmem
      have hno_reach : ∀ y, G.PreReach (M.denote pulled) (M.denote frontier₀) y →
          y ∉ M.denote R₁ := by
        intro y hy
        induction hy with
        | base hyF =>
          intro hyR
          exact Set.disjoint_left.mp hdisj₀ (ci.hR_sub (hinner_inv.hR_sub hyR)) hyF
        | @step a b _ hyz hz ih =>
          intro hyR
          have hz_un := preReach_mem_union hz
          have hz_in : b ∈ M.denote frontier₀ ∪ (M.denote pulled \ M.denote R₀) := by
            rcases hz_un with hzP | hzF
            · exact Or.inr ⟨hzP, fun h => ih (hR_eq.symm ▸ h)⟩
            · exact Or.inl hzF
          exact hno_old₁ a hyR b hz_in hyz
      obtain ⟨x, hxR₀⟩ := (M.isEmpty_false_iff ci.hrem).mp hne
      exact hno_reach x (hreach₀ (ci.hR_sub hxR₀)) (hR_eq.symm ▸ hxR₀)
    · have ha_f : O.isEmpty added₁ = false := Bool.eq_false_iff.mpr ha
      simp only [ha_f, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      refine ⟨{
        hrem := hinner_inv.hrem
        hfront := hinner_inv.hadded
        hlayers := hinner_inv.hlayers
        hR_sub := Set.Subset.trans hinner_inv.hR_sub ci.hR_sub
        hunion := hinner_inv.hunion
        hpw := hinner_inv.hpw
        hF_sub := by
          rw [hinner_inv.hadded_eq]
          intro x hx
          exact Or.inr ⟨ci.hR_sub hx.1, hx.2⟩
        hstep := hinner_inv.hstep
        hno_old := fun v hv w hw hna => by
          rw [hinner_inv.hadded_eq] at hna
          have hw_old : w ∈ M.denote frontier₀ ∪ (M.denote pulled \ M.denote R₀) := by
            rcases hw with hwF | ⟨hwP, hwnR₁⟩
            · exact Or.inl hwF
            · exact Or.inr ⟨hwP, fun hwR₀ => hna ⟨hwR₀, hwnR₁⟩⟩
          exact hno_old₁ v hv w hw_old }, ?_⟩
      change measure _ < measure _
      dsimp only [measure]
      have hR₁_eq : M.denote R₁ = M.denote R₀ \ M.denote added₁ := by
        rw [hinner_inv.hadded_eq]
        ext x
        simp only [Set.mem_sdiff]
        constructor
        · intro hx
          exact ⟨hinner_inv.hR_sub hx, fun h => h.2 hx⟩
        · intro hx
          by_contra h
          exact hx.2 ⟨hx.1, h⟩
      rw [hR₁_eq]
      exact ncard_sdiff_lt_of_nonempty (M.denote_finite R₀ ci.hrem)
        (by rw [hinner_inv.hadded_eq]; exact Set.sdiff_subset)
        ((M.isEmpty_false_iff hinner_inv.hadded).mp ha_f)
  · have hne_t : O.isEmpty R₀ = true := Bool.eq_true_of_not_eq_false hne
    have hR_e : M.denote R₀ = ∅ := (M.isEmpty_iff ci.hrem).mp hne_t
    simp only [hne_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    exact ⟨ci.hlayers, ci.hpw, by rw [ci.hunion, hR_e, Set.sdiff_empty], ci.hstep⟩

theorem chainLayersCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (pulled frontier₀ : S) : ChainLayersCorrect G O M pulled frontier₀ :=
  chainLayers_correct_base M.toBase pulled frontier₀

/-! ### `attrSaturation` -/

private structure SatInv {G : Game V} {O : SetOps S} (M : SetModel V G O)
    (X : S) (α : Player) (U Z : S) (layers : List S) (added : S) (running : Bool) : Prop where
  hZ : M.Valid Z
  hlayers : ∀ L ∈ layers, M.Valid L
  hadded : M.Valid added
  hadded_sub : M.denote added ⊆ M.denote Z
  hinv : LayerInv G (M.denote X) α (M.denote U) (M.denote Z) (layers.map M.denote)
  hno_α_old : running = true →
    ∀ v ∈ M.denote X \ M.denote Z, G.owner v = α →
      ∀ w ∈ M.denote Z, w ∉ M.denote added → ¬ G.edge v w
  hno_opp_old : running = true →
    ∀ v ∈ M.denote X \ M.denote Z, G.owner v ≠ α →
      ∃ w ∈ M.denote X, G.edge v w ∧ (w ∉ M.denote Z ∨ w ∈ M.denote added)
  hclosed_α : running = false →
    ∀ v ∈ M.denote X \ M.denote Z, G.owner v = α → ∀ w ∈ M.denote Z, ¬ G.edge v w
  hclosed_opp : running = false →
    ∀ v ∈ M.denote X \ M.denote Z, G.owner v ≠ α →
      ∃ w ∈ M.denote X \ M.denote Z, G.edge v w

theorem attrSaturationCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (X : S) (α : Player) (U : S) : AttrSaturationCorrect G O M X α U := by
  intro hX hU hsub hUX
  unfold attrSaturation
  dsimp only [Id.run_bind, Id.run_pure]
  set constraint := O.inter X (O.playerSet α)
  have hcon_v : M.Valid constraint := M.inter_valid X _ hX (M.playerSet_valid α)
  have hcon_d : M.denote constraint = {v ∈ M.denote X | G.owner v = α} := by
    rw [M.inter_denote X _ hX (M.playerSet_valid α), M.playerSet_denote α]
    rfl
  let measure : S × List S × S × Bool → ℕ :=
    fun s => (M.denote X \ M.denote s.1).ncard + if s.2.2.2 then 1 else 0
  have hinit : SatInv M X α U U [U] U true :=
    { hZ := hU
      hlayers := by simp [hU]
      hadded := hU
      hadded_sub := Set.Subset.rfl
      hinv := LayerInv.init hUX
      hno_α_old := fun _ _ _ _ _ hw hnot => absurd hw hnot
      hno_opp_old := fun _ v hv _ => by
        obtain ⟨w, hwX, he⟩ := hsub v hv.1
        exact ⟨w, hwX, he, by tauto⟩
      hclosed_α := fun h => by simp at h
      hclosed_opp := fun h => by simp at h }
  refine MercLib.Util.whileInduction _
    (InvImage.wf measure Nat.lt_wfRel.wf)
    (fun s => SatInv M X α U s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => M.Valid s.1 ∧ (∀ L ∈ s.2.1, M.Valid L) ∧
      M.denote s.1 = G.attr (M.denote X) α (M.denote U) ∧
      G.AttrLayers (M.denote X) α (M.denote U) (s.2.1.map M.denote))
    ?_ (U, [U], U, true) hinit
  rintro ⟨Z, layers, added, running⟩ si
  cases running with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    obtain ⟨hZeq, hlayers⟩ := si.hinv.toAttr_and_attrLayers (si.hclosed_α rfl) (si.hclosed_opp rfl)
    exact ⟨si.hZ, si.hlayers, hZeq, hlayers⟩
  | true =>
    simp only [↓reduceIte, Id.run_bind]
    set saturated := O.preSat constraint Z
    set pulledIn := O.diff saturated Z
    have hsat_v : M.Valid saturated := M.preSat_valid constraint Z hcon_v si.hZ
    have hsat_d : M.denote saturated = {x | G.PreReach (M.denote constraint) (M.denote Z) x} :=
      M.preSat_denote constraint Z hcon_v si.hZ
    have hZ_sub_sat : M.denote Z ⊆ M.denote saturated := fun x hx => by
      rw [hsat_d]
      exact Game.PreReach.base hx
    have hsat_sub_X : M.denote saturated ⊆ M.denote X := fun x hx => by
      rw [hsat_d] at hx
      rcases preReach_mem_union hx with hxC | hxZ
      · rw [hcon_d] at hxC
        exact hxC.1
      · exact si.hinv.sub hxZ
    have hpull_v : M.Valid pulledIn := M.diff_valid saturated Z hsat_v si.hZ
    have hpull_d : M.denote pulledIn = M.denote saturated \ M.denote Z :=
      M.diff_denote saturated Z hsat_v si.hZ
    have hpull_in_C : ∀ x ∈ M.denote pulledIn, x ∈ M.denote constraint := by
      intro x hx
      rw [hpull_d, hsat_d] at hx
      cases h : hx.1 with
      | base hxZ => exact absurd hxZ hx.2
      | step hxC _ _ => exact hxC
    have hpull_sub_X : M.denote pulledIn ⊆ M.denote X := fun x hx => by
      have hxC := hpull_in_C x hx
      rw [hcon_d] at hxC
      exact hxC.1
    have hpull_α : ∀ v ∈ M.denote pulledIn, G.owner v = α := fun v hv => by
      have hvC := hpull_in_C v hv
      rw [hcon_d] at hvC
      exact hvC.2
    have hdisj_Z_pull : Disjoint (M.denote Z) (M.denote pulledIn) := by
      rw [hpull_d, Set.disjoint_left]
      exact fun _ hxZ hxp => hxp.2 hxZ
    have hZ_union_pull : M.denote Z ∪ M.denote pulledIn = M.denote saturated := by
      rw [hpull_d]
      exact Set.union_sdiff_cancel hZ_sub_sat
    -- Closedness of `saturated` under α-predecessors
    have hsat_closed_α : ∀ v ∈ M.denote X \ M.denote saturated, G.owner v = α →
        ∀ w ∈ M.denote saturated, ¬ G.edge v w := by
      intro v hv ho w hw he
      apply hv.2
      rw [hsat_d] at hw ⊢
      exact Game.PreReach.step (by rw [hcon_d]; exact ⟨hv.1, ho⟩) he hw
    -- Reachability inside `pulledIn` to `added` (to invoke `chainLayersCorrect`)
    have hpull_reach : M.denote pulledIn ⊆
        {x | G.PreReach (M.denote pulledIn) (M.denote added) x} := by
      intro x hx
      rw [hpull_d] at hx
      have hx_pr : G.PreReach (M.denote constraint) (M.denote Z) x := by
        have hxs := hx.1
        rwa [hsat_d] at hxs
      have key : ∀ y, G.PreReach (M.denote constraint) (M.denote Z) y →
          y ∉ M.denote Z → G.PreReach (M.denote pulledIn) (M.denote added) y := by
        intro y hy
        induction hy with
        | base hyZ => intro hnyZ; exact absurd hyZ hnyZ
        | @step a b haC hab hb ih =>
          intro hnaZ
          have ha_pull : a ∈ M.denote pulledIn := by
            rw [hpull_d, hsat_d]
            exact ⟨Game.PreReach.step haC hab hb, hnaZ⟩
          by_cases hbZ : b ∈ M.denote Z
          · have hb_add : b ∈ M.denote added := by
              by_contra hnb
              rw [hcon_d] at haC
              exact si.hno_α_old rfl a ⟨haC.1, hnaZ⟩ haC.2 b hbZ hnb hab
            exact Game.PreReach.step ha_pull hab (Game.PreReach.base hb_add)
          · exact Game.PreReach.step ha_pull hab (ih hbZ)
      exact key x hx_pr hx.2
    have hdisj_pull_add : Disjoint (M.denote pulledIn) (M.denote added) :=
      hdisj_Z_pull.symm.mono_right si.hadded_sub
    obtain ⟨hcl_v, hcl_pw, hcl_un, hcl_step⟩ :=
      chainLayersCorrect G O M pulledIn added hpull_v si.hadded hdisj_pull_add hpull_reach
    set ls₂ := chainLayers O pulledIn added
    have hlayers₁_v : ∀ L ∈ layers ++ ls₂, M.Valid L := fun L hL => by
      rcases List.mem_append.mp hL with hL | hL
      · exact si.hlayers L hL
      · exact hcl_v L hL
    have hlayers₁_inv : LayerInv G (M.denote X) α (M.denote U) (M.denote saturated)
        ((layers ++ ls₂).map M.denote) := by
      rw [List.map_append, ← hZ_union_pull]
      refine si.hinv.append_alpha hpull_sub_X hpull_α hdisj_Z_pull hcl_pw ?_ ?_
      · rw [← hcl_un]
        ext x
        simp only [Set.mem_iUnion, Fin.getElem_fin, List.getElem_map]
        constructor
        · rintro ⟨⟨i, hi⟩, hmem⟩
          exact ⟨⟨i, by simpa using hi⟩, hmem⟩
        · rintro ⟨⟨i, hi⟩, hmem⟩
          exact ⟨⟨i, by simpa using hi⟩, hmem⟩
      · intro i hi v hv
        rw [List.length_map] at hi
        rw [List.getElem_map] at hv
        obtain ⟨w, he, hw_add | ⟨j, hj, hwj⟩⟩ := hcl_step i hi v hv
        · exact ⟨w, he, Or.inl (si.hadded_sub hw_add)⟩
        · refine ⟨w, he, Or.inr ⟨j, hj, ?_⟩⟩
          rw [List.getElem_map]
          exact hwj
    -- Forced opponent step
    set added₁ := O.union added pulledIn
    set outside := O.diff X saturated
    have hadd₁_v : M.Valid added₁ := M.union_valid added pulledIn si.hadded hpull_v
    have hadd₁_d : M.denote added₁ = M.denote added ∪ M.denote pulledIn :=
      M.union_denote added pulledIn si.hadded hpull_v
    have hout_v : M.Valid outside := M.diff_valid X saturated hX hsat_v
    have hout_d : M.denote outside = M.denote X \ M.denote saturated :=
      M.diff_denote X saturated hX hsat_v
    have hoI : M.Valid (O.inter outside (O.playerSet α.opp)) :=
      M.inter_valid outside _ hout_v (M.playerSet_valid α.opp)
    have hoC : M.Valid (O.diff (O.inter outside (O.playerSet α.opp)) O.empty) :=
      M.diff_valid _ _ hoI M.empty_valid
    obtain ⟨hf0_v, hf0_d⟩ := M.toBase.pre_spec hoC hadd₁_v
    obtain ⟨hf_v, hf_d⟩ := M.toBase.filterForced_forIn_spec hf0_v hout_v
    set forced := (forIn (m := Id) (List.finRange O.numGroups)
      (O.pre (O.diff (O.inter outside (O.playerSet α.opp)) O.empty) added₁)
      (fun g r => pure (ForInStep.yield (O.diff r (O.preGroup g r outside))))).run
    have hforced_d : M.denote forced =
        {x ∈ M.denote X \ M.denote saturated | G.owner x ≠ α ∧
          (∃ y ∈ M.denote added₁, G.edge x y) ∧
          ∀ y ∈ M.denote X \ M.denote saturated, ¬ G.edge x y} := by
      change M.toBase.denote forced = _
      rw [hf_d, hf0_d]
      dsimp only [SetModel.toBase]
      rw [M.diff_denote _ _ hoI M.empty_valid, M.empty_denote,
        M.inter_denote _ _ hout_v (M.playerSet_valid α.opp),
        M.playerSet_denote α.opp, hout_d]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff,
        Set.mem_empty_iff_false, not_false_eq_true, and_true, player_eq_opp_iff]
      grind
    -- Key opponent escape property for `v ∈ (X \ saturated) \ forced`
    have hopp_escape : ∀ v ∈ M.denote X \ M.denote saturated, G.owner v ≠ α →
        v ∉ M.denote forced → ∃ w ∈ M.denote X \ M.denote saturated, G.edge v w := by
      intro v hv ho hnf
      by_contra hno
      push Not at hno
      have hvZ : v ∈ M.denote X \ M.denote Z := ⟨hv.1, fun h => hv.2 (hZ_sub_sat h)⟩
      obtain ⟨w, hwX, he, hwZ | hwa⟩ := si.hno_opp_old rfl v hvZ ho
      · have hw_sat : w ∈ M.denote saturated := by
          by_contra hns
          exact hno w ⟨hwX, hns⟩ he
        have hw_add₁ : w ∈ M.denote added₁ := by
          rw [hadd₁_d, hpull_d]
          exact Or.inr ⟨hw_sat, hwZ⟩
        exact hnf (by rw [hforced_d]; exact ⟨hv, ho, ⟨w, hw_add₁, he⟩, hno⟩)
      · have hw_add₁ : w ∈ M.denote added₁ := by
          rw [hadd₁_d]
          exact Or.inl hwa
        exact hnf (by rw [hforced_d]; exact ⟨hv, ho, ⟨w, hw_add₁, he⟩, hno⟩)
    by_cases hf_e : O.isEmpty forced = true
    · simp only [hf_e, ↓reduceIte, Id.run_pure]
      have hforced_empty : M.denote forced = ∅ := (M.toBase.isEmpty_iff hf_v).mp hf_e
      refine ⟨{
        hZ := hsat_v
        hlayers := hlayers₁_v
        hadded := hadd₁_v
        hadded_sub := by
          rw [hadd₁_d, hpull_d]
          exact Set.union_subset (Set.Subset.trans si.hadded_sub hZ_sub_sat) Set.sdiff_subset
        hinv := hlayers₁_inv
        hno_α_old := fun h => by simp at h
        hno_opp_old := fun h => by simp at h
        hclosed_α := fun _ => hsat_closed_α
        hclosed_opp := fun _ v hv ho =>
          hopp_escape v hv ho (by rw [hforced_empty]; exact Set.notMem_empty v) }, ?_⟩
      change measure _ < measure _
      dsimp only [measure]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : (M.denote X \ M.denote saturated).ncard ≤ (M.denote X \ M.denote Z).ncard :=
        Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right hZ_sub_sat)
          ((M.denote_finite X hX).subset Set.sdiff_subset)
      omega
    · have hf_ne : O.isEmpty forced = false := Bool.eq_false_iff.mpr hf_e
      simp only [hf_ne, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      have hZ'_v : M.Valid (O.union saturated forced) := M.union_valid saturated forced hsat_v hf_v
      have hZ'_d : M.denote (O.union saturated forced) = M.denote saturated ∪ M.denote forced :=
        M.union_denote saturated forced hsat_v hf_v
      have hforced_sub_out : M.denote forced ⊆ M.denote X \ M.denote saturated := by
        rw [hforced_d]
        intro x hx
        exact hx.1
      have hdisj_sat_f : Disjoint (M.denote saturated) (M.denote forced) := by
        rw [Set.disjoint_left]
        exact fun x hxs hxf => (hforced_sub_out hxf).2 hxs
      refine ⟨{
        hZ := hZ'_v
        hlayers := fun L hL => by
          rcases List.mem_append.mp hL with hL | hL
          · exact hlayers₁_v L hL
          · simp only [List.mem_singleton] at hL
            exact hL ▸ hf_v
        hadded := hf_v
        hadded_sub := by rw [hZ'_d]; exact Set.subset_union_right
        hinv := by
          rw [List.map_append, List.map_singleton, hZ'_d]
          refine hlayers₁_inv.snoc (fun x hx => (hforced_sub_out hx).1) hdisj_sat_f ?_
          intro v hv
          rw [hforced_d] at hv
          obtain ⟨-, ho, -, hall⟩ := hv
          refine ⟨fun h => absurd h ho, fun _ w hwX he => ?_⟩
          by_contra hws
          exact hall w ⟨hwX, hws⟩ he
        hno_α_old := fun _ v hv ho w hw hnf => by
          rw [hZ'_d] at hv hw
          exact hsat_closed_α v ⟨hv.1, fun h => hv.2 (Or.inl h)⟩ ho w (hw.resolve_right hnf)
        hno_opp_old := fun _ v hv ho => by
          rw [hZ'_d] at hv
          have hv_sat : v ∈ M.denote X \ M.denote saturated := ⟨hv.1, fun h => hv.2 (Or.inl h)⟩
          have hv_nf : v ∉ M.denote forced := fun h => hv.2 (Or.inr h)
          obtain ⟨w, hw, he⟩ := hopp_escape v hv_sat ho hv_nf
          refine ⟨w, hw.1, he, ?_⟩
          by_cases hwf : w ∈ M.denote forced
          · exact Or.inr hwf
          · left
            rw [hZ'_d]
            rintro (hws | hwf')
            · exact hw.2 hws
            · exact hwf hwf'
        hclosed_α := fun h => by simp at h
        hclosed_opp := fun h => by simp at h }, ?_⟩
      change measure _ < measure _
      dsimp only [measure]
      simp only [↓reduceIte]
      have hlt_sat : (M.denote X \ M.denote (O.union saturated forced)).ncard <
          (M.denote X \ M.denote saturated).ncard := by
        have heq : M.denote X \ M.denote (O.union saturated forced) =
            (M.denote X \ M.denote saturated) \ M.denote forced := by
          rw [hZ'_d]
          ext x
          simp only [Set.mem_sdiff, Set.mem_union]
          tauto
        rw [heq]
        exact ncard_sdiff_lt_of_nonempty ((M.denote_finite X hX).subset Set.sdiff_subset)
          hforced_sub_out ((M.toBase.isEmpty_false_iff hf_v).mp hf_ne)
      have hle : (M.denote X \ M.denote saturated).ncard ≤ (M.denote X \ M.denote Z).ncard :=
        Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right hZ_sub_sat)
          ((M.denote_finite X hX).subset Set.sdiff_subset)
      omega

end MercLib.ParityGame
