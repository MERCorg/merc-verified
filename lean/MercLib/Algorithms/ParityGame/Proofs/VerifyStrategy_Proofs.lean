module

public import MercLib.Algorithms.ParityGame.VerifyStrategy
import all MercLib.Algorithms.ParityGame.Proofs.LayerTree_Proofs
import all MercLib.Algorithms.ParityGame.Proofs.SymbolicAttractor_Proofs
import all MercLib.Algorithms.ParityGame.Proofs.ZielonkaLayered_Proofs
import all MercLib.Util.Proofs.While_Proofs

@[expose] public section

/-!
# Proofs: strategy restriction and symbolic strategy verification

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorems are
stated in `Challenges/ParityGame.lean` (human-vetted).
-/

namespace MercLib.ParityGame

variable {V S : Type*}

private theorem foldl_union_valid (G : Game V) (O : SetOps S) (M : SetModel V G O)
    {ι : Type*} (f : ι → S) (l : List ι) (acc : S)
    (hacc : M.Valid acc) (hf : ∀ a ∈ l, M.Valid (f a)) :
    M.Valid (l.foldl (fun a b => O.union a (f b)) acc) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    exact ih (O.union acc (f x)) (M.union_valid _ _ hacc (hf x List.mem_cons_self))
      (fun a ha => hf a (List.mem_cons_of_mem x ha))

private theorem foldl_union_denote (G : Game V) (O : SetOps S) (M : SetModel V G O)
    {ι : Type*} (f : ι → S) (l : List ι) (acc : S)
    (hacc : M.Valid acc) (hf : ∀ a ∈ l, M.Valid (f a)) :
    M.denote (l.foldl (fun a b => O.union a (f b)) acc) =
      M.denote acc ∪ ⋃ a ∈ l, M.denote (f a) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have hx : M.Valid (f x) := hf x List.mem_cons_self
    have hxs : ∀ a ∈ xs, M.Valid (f a) := fun a ha => hf a (List.mem_cons_of_mem x ha)
    simp only [List.foldl_cons]
    rw [ih (O.union acc (f x)) (M.union_valid _ _ hacc hx) hxs, M.union_denote _ _ hacc hx]
    ext v
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
    grind

private theorem strategyMoves_visit_spec (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (u v : S)
    (hpieces : ∀ piece ∈ pieces, ∀ L ∈ piece, M.Valid L)
    (hu : M.Valid u) (hv : M.Valid v) :
    let trees := StrategyMoves.build O (O.playerSet α) pieces
    let pairs := StrategyMoves.visit O trees u (some v)
    (∀ p ∈ pairs, M.Valid p.1 ∧ M.Valid p.2) ∧
    ∀ x y : V,
      (∃ p ∈ pairs, x ∈ M.denote p.1 ∧ y ∈ M.denote p.2) ↔
        x ∈ M.denote u ∧ y ∈ M.denote v ∧ G.owner x = α ∧
          ∃ piece ∈ pieces, ∃ (i j : ℕ) (hi : i < piece.length) (hj : j < i),
            x ∈ M.denote piece[i] ∧ y ∈ M.denote (piece[j]'(Nat.lt_trans hj hi)) := by
  dsimp only
  have hown : M.Valid (O.playerSet α) := M.playerSet_valid α
  have hown_den : M.denote (O.playerSet α) = {x | G.owner x = α} := M.playerSet_denote α
  constructor
  · intro p hp
    simp only [StrategyMoves.visit, List.mem_flatMap, StrategyMoves.build, List.mem_filterMap] at hp
    obtain ⟨tree, ⟨piece, hpmem, htree⟩, hpt⟩ := hp
    split_ifs at htree with hlen hsrc
    obtain rfl := Option.some.inj htree
    have hne : piece ≠ [] := by intro h; simp [h] at hlen
    exact (layerTreeMovesCorrect G O M (O.playerSet α) piece u (some v) hown hne
      (hpieces piece hpmem) hu (fun _ h => Option.some.inj h ▸ hv)).1 p hpt
  · intro x y
    constructor
    · rintro ⟨p, hp, hxp, hyp⟩
      simp only [StrategyMoves.visit, List.mem_flatMap, StrategyMoves.build, List.mem_filterMap] at hp
      obtain ⟨tree, ⟨piece, hpmem, htree⟩, hpt⟩ := hp
      split_ifs at htree with hlen hsrc
      obtain rfl := Option.some.inj htree
      have hne : piece ≠ [] := by intro h; simp [h] at hlen
      have hlt := (layerTreeMovesCorrect G O M (O.playerSet α) piece u (some v) hown hne
        (hpieces piece hpmem) hu (fun _ h => Option.some.inj h ▸ hv)).2 x y
      obtain ⟨hxu, hyv, hxo, i, j, hi, hj, hxi, hyj⟩ := hlt.1 ⟨p, hpt, hxp, hyp⟩
      rw [hown_den, Set.mem_ofPred_eq] at hxo
      exact ⟨hxu, hyv v rfl, hxo, piece, hpmem, i, j, hi, hj, hxi, hyj⟩
    · rintro ⟨hxu, hyv, hxo, piece, hpmem, i, j, hi, hj, hxi, hyj⟩
      have hne : piece ≠ [] := by intro h; simp [h] at hi
      have hlen : ¬ piece.length < 2 := by omega
      have hbuild := build_spec G O M (O.playerSet α) hown piece hne (hpieces piece hpmem) 0
      rcases hbuild with ⟨_, hsrc_v, _, hsrc_m⟩
      have hx_own : x ∈ M.denote (O.playerSet α) := by rw [hown_den]; exact hxo
      have hx_src : x ∈ M.denote (LayerTree.build O (O.playerSet α) piece 0).sources :=
        (hsrc_m x).2 ⟨hx_own, i, hi, by omega, hxi⟩
      have hsrc_ne : O.isEmpty (LayerTree.build O (O.playerSet α) piece 0).sources ≠ true := by
        intro hemp
        have h0 := (isEmpty_iff G O M hsrc_v).1 hemp
        rw [h0] at hx_src
        exact hx_src
      have hlt := (layerTreeMovesCorrect G O M (O.playerSet α) piece u (some v) hown hne
        (hpieces piece hpmem) hu (fun _ h => Option.some.inj h ▸ hv)).2 x y
      obtain ⟨p, hpt, hxp, hyp⟩ := hlt.2 ⟨hxu, fun _ h => Option.some.inj h ▸ hyv, hx_own,
        i, j, hi, hj, hxi, hyj⟩
      refine ⟨p, ?_, hxp, hyp⟩
      simp only [StrategyMoves.visit, List.mem_flatMap, StrategyMoves.build, List.mem_filterMap]
      refine ⟨LayerTree.build O (O.playerSet α) piece 0, ⟨piece, hpmem, ?_⟩, hpt⟩
      simp only [hlen, ↓reduceIte, hsrc_ne, Bool.false_eq_true]

private theorem layeredMoves_map_iff (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (x y : V) :
    G.LayeredMoves Set.univ α (pieces.map (·.map M.denote)) x y ↔
      G.owner x = α ∧ G.edge x y ∧
        ∃ piece ∈ pieces, ∃ (i j : ℕ) (hi : i < piece.length) (hj : j < i),
          x ∈ M.denote piece[i] ∧ y ∈ M.denote (piece[j]'(Nat.lt_trans hj hi)) := by
  simp only [Game.LayeredMoves, Game.PieceMoves, List.mem_map, Set.mem_univ, true_and]
  constructor
  · rintro ⟨p', ⟨piece, hpmem, rfl⟩, ho, hedge, i, j, hi, hj, hxi, hyj⟩
    simp only [List.length_map, List.getElem_map] at hi hxi hyj
    exact ⟨ho, hedge, piece, hpmem, i, j, hi, hj, hxi, hyj⟩
  · rintro ⟨ho, hedge, piece, hpmem, i, j, hi, hj, hxi, hyj⟩
    refine ⟨piece.map M.denote, ⟨piece, hpmem, rfl⟩, ho, hedge, i, j,
      by simp [hi], hj, by simpa using hxi, by simpa using hyj⟩

private theorem preGroupRestricted_spec (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (g : Fin O.numGroups) (u v : S)
    (hpieces : ∀ piece ∈ pieces, ∀ L ∈ piece, M.Valid L)
    (hu : M.Valid u) (hv : M.Valid v) :
    let trees := StrategyMoves.build O (O.playerSet α) pieces
    let res := preGroupRestricted O α trees g u v
    M.Valid res ∧
      M.denote res = {x ∈ M.denote u | ∃ y ∈ M.denote v, M.groupEdge g x y ∧
        (G.owner x = α → G.LayeredMoves Set.univ α (pieces.map (·.map M.denote)) x y)} := by
  dsimp only [preGroupRestricted]
  set trees := StrategyMoves.build O (O.playerSet α) pieces
  set pairs := StrategyMoves.visit O trees u (some v)
  have hvisit := strategyMoves_visit_spec G O M α pieces u v hpieces hu hv
  have hopp_u : M.Valid (O.diff u (O.playerSet α)) := M.diff_valid _ _ hu (M.playerSet_valid α)
  have hopp_v : M.Valid (O.preGroup g (O.diff u (O.playerSet α)) v) :=
    M.preGroup_valid g _ _ hopp_u hv
  have hf_v : ∀ p ∈ pairs, M.Valid (O.preGroup g p.1 p.2) :=
    fun p hp => M.preGroup_valid g _ _ (hvisit.1 p hp).1 (hvisit.1 p hp).2
  have hown_v : M.Valid (pairs.foldl (fun acc (srcs, tgts) =>
      O.union acc (O.preGroup g srcs tgts)) O.empty) :=
    foldl_union_valid G O M (fun p => O.preGroup g p.1 p.2) pairs O.empty M.empty_valid hf_v
  refine ⟨M.union_valid _ _ hopp_v hown_v, ?_⟩
  rw [M.union_denote _ _ hopp_v hown_v, M.preGroup_denote g _ _ hopp_u hv,
    M.diff_denote _ _ hu (M.playerSet_valid α), M.playerSet_denote α]
  have hfold : M.denote (pairs.foldl (fun acc (srcs, tgts) =>
      O.union acc (O.preGroup g srcs tgts)) O.empty) =
      M.denote O.empty ∪ ⋃ p ∈ pairs, M.denote (O.preGroup g p.1 p.2) :=
    foldl_union_denote G O M (fun p => O.preGroup g p.1 p.2) pairs O.empty M.empty_valid hf_v
  rw [hfold, M.empty_denote, Set.empty_union]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion]
  constructor
  · rintro (⟨⟨hxu, hxne⟩, y, hyv, hge⟩ | ⟨p, hp, hxp⟩)
    · exact ⟨hxu, y, hyv, hge, fun ho => absurd ho hxne⟩
    · rw [M.preGroup_denote g _ _ (hvisit.1 p hp).1 (hvisit.1 p hp).2] at hxp
      obtain ⟨hxp1, y, hyp2, hge⟩ := hxp
      obtain ⟨hxu, hyv, hxo, hpiece⟩ := (hvisit.2 x y).1 ⟨p, hp, hxp1, hyp2⟩
      refine ⟨hxu, y, hyv, hge, fun _ => (layeredMoves_map_iff G O M α pieces x y).2 ?_⟩
      exact ⟨hxo, (M.edge_eq x y).2 ⟨g, hge⟩, hpiece⟩
  · rintro ⟨hxu, y, hyv, hge, hstrat⟩
    by_cases ho : G.owner x = α
    · right
      obtain ⟨-, -, hpiece⟩ := (layeredMoves_map_iff G O M α pieces x y).1 (hstrat ho)
      obtain ⟨p, hp, hxp1, hyp2⟩ := (hvisit.2 x y).2 ⟨hxu, hyv, ho, hpiece⟩
      refine ⟨p, hp, ?_⟩
      rw [M.preGroup_denote g _ _ (hvisit.1 p hp).1 (hvisit.1 p hp).2]
      exact ⟨hxp1, y, hyp2, hge⟩
    · left
      exact ⟨⟨hxu, ho⟩, y, hyv, hge⟩

private theorem succGroupRestricted_spec (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (g : Fin O.numGroups) (u v : S)
    (hpieces : ∀ piece ∈ pieces, ∀ L ∈ piece, M.Valid L)
    (hu : M.Valid u) (hv : M.Valid v) :
    let trees := StrategyMoves.build O (O.playerSet α) pieces
    let res := succGroupRestricted O α trees g u v
    M.Valid res ∧
      M.denote res = {y ∈ M.denote v | ∃ x ∈ M.denote u, M.groupEdge g x y ∧
        (G.owner x = α → G.LayeredMoves Set.univ α (pieces.map (·.map M.denote)) x y)} := by
  dsimp only [succGroupRestricted]
  set trees := StrategyMoves.build O (O.playerSet α) pieces
  set pairs := StrategyMoves.visit O trees u (some v)
  have hvisit := strategyMoves_visit_spec G O M α pieces u v hpieces hu hv
  have hopp_u : M.Valid (O.diff u (O.playerSet α)) := M.diff_valid _ _ hu (M.playerSet_valid α)
  have hopp_v : M.Valid (O.succGroup g (O.diff u (O.playerSet α)) v) :=
    M.succGroup_valid g _ _ hopp_u hv
  have hf_v : ∀ p ∈ pairs, M.Valid (O.succGroup g p.1 p.2) :=
    fun p hp => M.succGroup_valid g _ _ (hvisit.1 p hp).1 (hvisit.1 p hp).2
  have hown_v : M.Valid (pairs.foldl (fun acc (srcs, tgts) =>
      O.union acc (O.succGroup g srcs tgts)) O.empty) :=
    foldl_union_valid G O M (fun p => O.succGroup g p.1 p.2) pairs O.empty M.empty_valid hf_v
  refine ⟨M.union_valid _ _ hopp_v hown_v, ?_⟩
  rw [M.union_denote _ _ hopp_v hown_v, M.succGroup_denote g _ _ hopp_u hv,
    M.diff_denote _ _ hu (M.playerSet_valid α), M.playerSet_denote α]
  have hfold : M.denote (pairs.foldl (fun acc (srcs, tgts) =>
      O.union acc (O.succGroup g srcs tgts)) O.empty) =
      M.denote O.empty ∪ ⋃ p ∈ pairs, M.denote (O.succGroup g p.1 p.2) :=
    foldl_union_denote G O M (fun p => O.succGroup g p.1 p.2) pairs O.empty M.empty_valid hf_v
  rw [hfold, M.empty_denote, Set.empty_union]
  ext y
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion]
  constructor
  · rintro (⟨hyv, x, ⟨hxu, hxne⟩, hge⟩ | ⟨p, hp, hyp⟩)
    · exact ⟨hyv, x, hxu, hge, fun ho => absurd ho hxne⟩
    · rw [M.succGroup_denote g _ _ (hvisit.1 p hp).1 (hvisit.1 p hp).2] at hyp
      obtain ⟨hyp2, x, hxp1, hge⟩ := hyp
      obtain ⟨hxu, hyv, hxo, hpiece⟩ := (hvisit.2 x y).1 ⟨p, hp, hxp1, hyp2⟩
      refine ⟨hyv, x, hxu, hge, fun _ => (layeredMoves_map_iff G O M α pieces x y).2 ?_⟩
      exact ⟨hxo, (M.edge_eq x y).2 ⟨g, hge⟩, hpiece⟩
  · rintro ⟨hyv, x, hxu, hge, hstrat⟩
    by_cases ho : G.owner x = α
    · right
      obtain ⟨-, -, hpiece⟩ := (layeredMoves_map_iff G O M α pieces x y).1 (hstrat ho)
      obtain ⟨p, hp, hxp1, hyp2⟩ := (hvisit.2 x y).2 ⟨hxu, hyv, ho, hpiece⟩
      refine ⟨p, hp, ?_⟩
      rw [M.succGroup_denote g _ _ (hvisit.1 p hp).1 (hvisit.1 p hp).2]
      exact ⟨hyp2, x, hxp1, hge⟩
    · left
      exact ⟨hyv, x, ⟨hxu, ho⟩, hge⟩

private theorem succRestricted_spec (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (u v : S)
    (hpieces : ∀ piece ∈ pieces, ∀ L ∈ piece, M.Valid L)
    (hu : M.Valid u) (hv : M.Valid v) :
    let trees := StrategyMoves.build O (O.playerSet α) pieces
    let res := succRestricted O α trees u v
    M.Valid res ∧
      M.denote res = {y ∈ M.denote v | ∃ x ∈ M.denote u, G.edge x y ∧
        (G.owner x = α → G.LayeredMoves Set.univ α (pieces.map (·.map M.denote)) x y)} := by
  dsimp only [succRestricted]
  set trees := StrategyMoves.build O (O.playerSet α) pieces
  have hf_v : ∀ g ∈ List.finRange O.numGroups, M.Valid (succGroupRestricted O α trees g u v) :=
    fun g _ => (succGroupRestricted_spec G O M α pieces g u v hpieces hu hv).1
  refine ⟨foldl_union_valid G O M (fun g => succGroupRestricted O α trees g u v) _ O.empty
      M.empty_valid hf_v, ?_⟩
  rw [foldl_union_denote G O M (fun g => succGroupRestricted O α trees g u v) _ O.empty
      M.empty_valid hf_v, M.empty_denote, Set.empty_union]
  ext y
  simp only [Set.mem_iUnion, List.mem_finRange, exists_true_left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hy⟩
    rw [(succGroupRestricted_spec G O M α pieces g u v hpieces hu hv).2] at hy
    obtain ⟨hyv, x, hxu, hge, hstrat⟩ := hy
    exact ⟨hyv, x, hxu, (M.edge_eq x y).2 ⟨g, hge⟩, hstrat⟩
  · rintro ⟨hyv, x, hxu, hedge, hstrat⟩
    obtain ⟨g, hge⟩ := (M.edge_eq x y).1 hedge
    refine ⟨g, ?_⟩
    rw [(succGroupRestricted_spec G O M α pieces g u v hpieces hu hv).2]
    exact ⟨hyv, x, hxu, hge, hstrat⟩

theorem preRestrictedCorrect (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (u v : S) :
    PreRestrictedCorrect G O M α pieces u v := by
  intro hpieces hu hv
  dsimp only [preRestricted]
  set trees := StrategyMoves.build O (O.playerSet α) pieces
  have hf_v : ∀ g ∈ List.finRange O.numGroups, M.Valid (preGroupRestricted O α trees g u v) :=
    fun g _ => (preGroupRestricted_spec G O M α pieces g u v hpieces hu hv).1
  refine ⟨foldl_union_valid G O M (fun g => preGroupRestricted O α trees g u v) _ O.empty
      M.empty_valid hf_v, ?_⟩
  rw [foldl_union_denote G O M (fun g => preGroupRestricted O α trees g u v) _ O.empty
      M.empty_valid hf_v, M.empty_denote, Set.empty_union]
  ext x
  simp only [Set.mem_iUnion, List.mem_finRange, exists_true_left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hx⟩
    rw [(preGroupRestricted_spec G O M α pieces g u v hpieces hu hv).2] at hx
    obtain ⟨hxu, y, hyv, hge, hstrat⟩ := hx
    exact ⟨hxu, y, hyv, (M.edge_eq x y).2 ⟨g, hge⟩, hstrat⟩
  · rintro ⟨hxu, y, hyv, hedge, hstrat⟩
    obtain ⟨g, hge⟩ := (M.edge_eq x y).1 hedge
    refine ⟨g, ?_⟩
    rw [(preGroupRestricted_spec G O M α pieces g u v hpieces hu hv).2]
    exact ⟨hxu, y, hyv, hge, hstrat⟩

private def edgeRes (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (x y : V) : Prop :=
  G.edge x y ∧ (G.owner x = α → G.LayeredMoves Set.univ α (pieces.map (·.map M.denote)) x y)

private def groupEdgeRes (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (g : Fin O.numGroups) (x y : V) : Prop :=
  M.groupEdge g x y ∧ (G.owner x = α → G.LayeredMoves Set.univ α (pieces.map (·.map M.denote)) x y)

private theorem edgeRes_iff_exists_group (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S)) (x y : V) :
    edgeRes G O M α pieces x y ↔ ∃ g, groupEdgeRes G O M α pieces g x y := by
  simp only [edgeRes, groupEdgeRes, M.edge_eq]
  grind

private theorem player_opp_ne (α : Player) : α.opp ≠ α := by
  cases α <;> decide

private theorem player_opp_opp (α : Player) : α.opp.opp = α := by
  cases α <;> rfl

private theorem sinksα_spec (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S))
    (hpieces : ∀ piece ∈ pieces, ∀ L ∈ piece, M.Valid L) :
    let trees := StrategyMoves.build O (O.playerSet α) pieces
    let own := O.playerSet α
    let sinksα := O.diff own (preRestricted O α trees own O.allVertices)
    M.Valid sinksα ∧
      ∀ x, x ∈ M.denote sinksα ↔ G.owner x = α ∧ ¬ ∃ y, edgeRes G O M α pieces x y := by
  dsimp only
  set trees := StrategyMoves.build O (O.playerSet α) pieces
  set own := O.playerSet α
  have hown_v : M.Valid own := M.playerSet_valid α
  obtain ⟨hpre_v, hpre_d⟩ :=
    preRestrictedCorrect G O M α pieces own O.allVertices hpieces hown_v M.allVertices_valid
  refine ⟨M.diff_valid _ _ hown_v hpre_v, fun x => ?_⟩
  rw [M.diff_denote _ _ hown_v hpre_v, hpre_d, M.playerSet_denote α, M.allVertices_denote]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_univ, true_and, edgeRes]
  grind

private theorem exists_edgeRes_of_not_mem_sinksα (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S))
    (hpieces : ∀ piece ∈ pieces, ∀ L ∈ piece, M.Valid L)
    (x : V)
    (hx : x ∉ M.denote (O.diff (O.playerSet α)
      (preRestricted O α (StrategyMoves.build O (O.playerSet α) pieces)
        (O.playerSet α) O.allVertices))) :
    ∃ y, edgeRes G O M α pieces x y := by
  by_cases ho : G.owner x = α
  · have hs := (sinksα_spec G O M α pieces hpieces).2 x
    by_contra hne
    exact hx (hs.2 ⟨ho, hne⟩)
  · obtain ⟨y, hy⟩ := G.total x
    exact ⟨y, hy, fun h => absurd h ho⟩

private structure DeadModel (V : Type*) {S : Type*} (R : SetOps S) (α : Player) where
  denote : S → Set V
  Valid : S → Prop
  denote_finite : ∀ a, Valid a → (denote a).Finite
  ext : ∀ a b, Valid a → Valid b → (a = b ↔ denote a = denote b)
  empty_valid : Valid R.empty
  empty_denote : denote R.empty = ∅
  union_valid : ∀ a b, Valid a → Valid b → Valid (R.union a b)
  union_denote : ∀ a b, Valid a → Valid b → denote (R.union a b) = denote a ∪ denote b
  inter_valid : ∀ a b, Valid a → Valid b → Valid (R.inter a b)
  inter_denote : ∀ a b, Valid a → Valid b → denote (R.inter a b) = denote a ∩ denote b
  diff_valid : ∀ a b, Valid a → Valid b → Valid (R.diff a b)
  diff_denote : ∀ a b, Valid a → Valid b → denote (R.diff a b) = denote a \ denote b
  allVertices_valid : Valid R.allVertices
  allVertices_denote : denote R.allVertices = Set.univ
  playerSet_opp_valid : Valid (R.playerSet α.opp)
  playerSet_opp_denote : denote (R.playerSet α.opp) = Set.univ
  playerSet_α_valid : Valid (R.playerSet α)
  playerSet_α_denote : denote (R.playerSet α) = ∅
  edge : V → V → Prop
  groupEdge : Fin R.numGroups → V → V → Prop
  edge_eq : ∀ x y, edge x y ↔ ∃ g, groupEdge g x y
  preGroup_valid : ∀ g u v, Valid u → Valid v → Valid (R.preGroup g u v)
  preGroup_denote : ∀ g u v, Valid u → Valid v →
    denote (R.preGroup g u v) = {x ∈ denote u | ∃ y ∈ denote v, groupEdge g x y}

private theorem DeadModel.isEmpty_iff {R : SetOps S} {α : Player} (D : DeadModel V R α)
    {a : S} (ha : D.Valid a) : R.isEmpty a = true ↔ D.denote a = ∅ := by
  unfold SetOps.isEmpty
  rw [@decide_eq_true_iff _ (R.decEq a R.empty), D.ext a R.empty ha D.empty_valid, D.empty_denote]

private theorem DeadModel.isEmpty_false_iff {R : SetOps S} {α : Player} (D : DeadModel V R α)
    {a : S} (ha : D.Valid a) : R.isEmpty a = false ↔ (D.denote a).Nonempty := by
  rw [Bool.eq_false_iff, ne_eq, D.isEmpty_iff ha, Set.nonempty_iff_ne_empty]

private theorem DeadModel.pre_foldl_spec {R : SetOps S} {α : Player} (D : DeadModel V R α)
    {u v : S} (hu : D.Valid u) (hv : D.Valid v) :
    ∀ (gs : List (Fin R.numGroups)) (acc : S), D.Valid acc →
      let res := gs.foldl (fun acc g => R.union acc (R.preGroup g u v)) acc
      D.Valid res ∧ D.denote res =
        D.denote acc ∪ {x ∈ D.denote u | ∃ g ∈ gs, ∃ y ∈ D.denote v, D.groupEdge g x y}
  | [], acc, hacc => by
    refine ⟨hacc, ?_⟩
    ext x; simp
  | g :: gs, acc, hacc => by
    have hg : D.Valid (R.preGroup g u v) := D.preGroup_valid g u v hu hv
    have hun : D.Valid (R.union acc (R.preGroup g u v)) := D.union_valid acc _ hacc hg
    obtain ⟨hval, hden⟩ := D.pre_foldl_spec hu hv gs (R.union acc (R.preGroup g u v)) hun
    refine ⟨hval, ?_⟩
    rw [List.foldl_cons, hden, D.union_denote _ _ hacc hg, D.preGroup_denote g u v hu hv]
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
    grind

private theorem DeadModel.pre_spec {R : SetOps S} {α : Player} (D : DeadModel V R α)
    {u v : S} (hu : D.Valid u) (hv : D.Valid v) :
    D.Valid (R.pre u v) ∧
      D.denote (R.pre u v) = {x ∈ D.denote u | ∃ y ∈ D.denote v, D.edge x y} := by
  unfold SetOps.pre
  obtain ⟨hval, hden⟩ := D.pre_foldl_spec hu hv (List.finRange R.numGroups) R.empty D.empty_valid
  refine ⟨hval, ?_⟩
  rw [hden, D.empty_denote, Set.empty_union]
  ext x
  simp only [Set.mem_ofPred_eq, List.mem_finRange, true_and, D.edge_eq]
  grind

private theorem DeadModel.filterForced_empty {R : SetOps S} {α : Player} (D : DeadModel V R α)
    {init outside : S} (hinit : D.Valid init) (hinit_e : D.denote init = ∅)
    (hout : D.Valid outside) :
    let res := (forIn (m := Id) (List.finRange R.numGroups) init
      (fun g r => pure (ForInStep.yield (R.diff r (R.preGroup g r outside))))).run
    D.Valid res ∧ D.denote res = ∅ := by
  dsimp only
  have hstep : ∀ g r, (D.Valid r ∧ D.denote r = ∅) →
      D.Valid (R.diff r (R.preGroup g r outside)) ∧
        D.denote (R.diff r (R.preGroup g r outside)) = ∅ := by
    intro g r ⟨hr_v, hr_e⟩
    have hpg_v : D.Valid (R.preGroup g r outside) := D.preGroup_valid g r outside hr_v hout
    refine ⟨D.diff_valid _ _ hr_v hpg_v, ?_⟩
    rw [D.diff_denote _ _ hr_v hpg_v, hr_e, Set.empty_sdiff]
  exact MercLib.Util.forInList_induction
    (fun g r => pure (ForInStep.yield (R.diff r (R.preGroup g r outside))))
    (fun r => D.Valid r ∧ D.denote r = ∅)
    hstep (List.finRange R.numGroups) init ⟨hinit, hinit_e⟩

private theorem DeadModel.controlPredecessors_opp_spec {R : SetOps S} {α : Player}
    (D : DeadModel V R α) {todo outside : S} (htodo : D.Valid todo) (hout : D.Valid outside) :
    let res := controlPredecessors R α.opp todo outside outside R.empty
    D.Valid res ∧ D.denote res =
      {x ∈ D.denote outside | ∃ y ∈ D.denote todo, D.edge x y} := by
  unfold controlPredecessors
  dsimp only [Id.run_bind, Id.run_pure]
  rw [player_opp_opp]
  have hαC_v : D.Valid (R.inter outside (R.playerSet α.opp)) :=
    D.inter_valid _ _ hout D.playerSet_opp_valid
  have hαC_d : D.denote (R.inter outside (R.playerSet α.opp)) = D.denote outside := by
    rw [D.inter_denote _ _ hout D.playerSet_opp_valid, D.playerSet_opp_denote, Set.inter_univ]
  obtain ⟨hαP_v, hαP_d⟩ := D.pre_spec hαC_v htodo
  rw [hαC_d] at hαP_d
  have hoppC_v : D.Valid (R.diff (R.inter outside (R.playerSet α)) R.empty) :=
    D.diff_valid _ _ (D.inter_valid _ _ hout D.playerSet_α_valid) D.empty_valid
  have hoppC_e : D.denote (R.diff (R.inter outside (R.playerSet α)) R.empty) = ∅ := by
    rw [D.diff_denote _ _ (D.inter_valid _ _ hout D.playerSet_α_valid) D.empty_valid,
      D.inter_denote _ _ hout D.playerSet_α_valid, D.playerSet_α_denote, Set.inter_empty,
      Set.empty_sdiff]
  obtain ⟨hfor0_v, hfor0_d⟩ := D.pre_spec hoppC_v htodo
  have hfor0_e : D.denote (R.pre (R.diff (R.inter outside (R.playerSet α)) R.empty) todo) = ∅ := by
    rw [hfor0_d, hoppC_e]; ext x; simp
  obtain ⟨hfor_v, hfor_e⟩ := D.filterForced_empty hfor0_v hfor0_e hout
  refine ⟨D.union_valid _ _ hαP_v hfor_v, ?_⟩
  rw [D.union_denote _ _ hαP_v hfor_v, hαP_d, hfor_e, Set.union_empty]

private structure DeadInv {R : SetOps S} {α : Player} (D : DeadModel V R α)
    (U Z todo outside : S) : Prop where
  hZ : D.Valid Z
  htodo : D.Valid todo
  hout : D.Valid outside
  hU_sub : D.denote U ⊆ D.denote Z
  htodo_sub : D.denote todo ⊆ D.denote Z
  hout_eq : D.denote outside = Set.univ \ D.denote Z
  hclosed : ∀ x, x ∉ D.denote Z → ∀ y ∈ D.denote Z, y ∉ D.denote todo → ¬ D.edge x y

private theorem DeadInv.init {R : SetOps S} {α : Player} (D : DeadModel V R α)
    {U : S} (hU : D.Valid U) :
    DeadInv D U U U (R.diff R.allVertices U) where
  hZ := hU
  htodo := hU
  hout := D.diff_valid _ _ D.allVertices_valid hU
  hU_sub := Set.Subset.rfl
  htodo_sub := Set.Subset.rfl
  hout_eq := by rw [D.diff_denote _ _ D.allVertices_valid hU, D.allVertices_denote]
  hclosed := fun _ _ _ hy hy' => absurd hy hy'

private theorem DeadInv.finish {R : SetOps S} {α : Player} {D : DeadModel V R α}
    {U Z todo outside : S} (hi : DeadInv D U Z todo outside) (he : R.isEmpty todo = true) :
    D.Valid Z ∧ D.denote U ⊆ D.denote Z ∧
      ∀ x y, D.edge x y → y ∈ D.denote Z → x ∈ D.denote Z := by
  have hte : D.denote todo = ∅ := (D.isEmpty_iff hi.htodo).mp he
  refine ⟨hi.hZ, hi.hU_sub, fun x y hedge hyZ => ?_⟩
  by_contra hxZ
  exact hi.hclosed x hxZ y hyZ (by rw [hte]; exact Set.notMem_empty y) hedge

private theorem DeadModel.attrFrontier_dead_spec {R : SetOps S} {α : Player}
    (D : DeadModel V R α) {U : S} (hU : D.Valid U) :
    let dead := (attrFrontier R R.allVertices α.opp U R.empty).1
    D.Valid dead ∧ D.denote U ⊆ D.denote dead ∧
      ∀ x y, D.edge x y → y ∈ D.denote dead → x ∈ D.denote dead := by
  unfold attrFrontier
  dsimp only [Id.run_bind, Id.run_pure]
  let measure : S × S × S × List S → ℕ :=
    fun s => (D.denote s.2.2.1).ncard + if R.isEmpty s.2.1 then 0 else 1
  refine MercLib.Util.whileInduction _
    (InvImage.wf measure Nat.lt_wfRel.wf)
    (fun s => DeadInv D U s.1 s.2.1 s.2.2.1)
    (fun s => D.Valid s.1 ∧ D.denote U ⊆ D.denote s.1 ∧
      ∀ x y, D.edge x y → y ∈ D.denote s.1 → x ∈ D.denote s.1)
    ?_ (U, U, R.diff R.allVertices U, [U]) (DeadInv.init D hU)
  rintro ⟨Z, todo, outside, layers⟩ hi
  dsimp only at hi
  by_cases hne : R.isEmpty todo = false
  · simp only [hne, Bool.not_false, ↓reduceIte]
    set pred := controlPredecessors R α.opp todo outside outside R.empty
    obtain ⟨hpred_v, hpred_d⟩ := D.controlPredecessors_opp_spec hi.htodo hi.hout
    set todo' := R.diff pred Z
    have htodo'_v : D.Valid todo' := D.diff_valid _ _ hpred_v hi.hZ
    have htodo'_d : D.denote todo' = D.denote pred := by
      rw [D.diff_denote _ _ hpred_v hi.hZ, hpred_d]
      ext x
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, hi.hout_eq, Set.mem_univ, true_and]
      tauto
    have htodo'_sub_out : D.denote todo' ⊆ D.denote outside := by
      rw [htodo'_d, hpred_d]
      exact fun x hx => hx.1
    set Z' := R.union Z todo'
    have hZ'_v : D.Valid Z' := D.union_valid _ _ hi.hZ htodo'_v
    have hZ'_d : D.denote Z' = D.denote Z ∪ D.denote todo' := D.union_denote _ _ hi.hZ htodo'_v
    set outside' := R.diff outside todo'
    have hout'_v : D.Valid outside' := D.diff_valid _ _ hi.hout htodo'_v
    have hout'_d : D.denote outside' = Set.univ \ D.denote Z' := by
      rw [D.diff_denote _ _ hi.hout htodo'_v, hi.hout_eq, hZ'_d]
      ext x; simp
    have hinv' : DeadInv D U Z' todo' outside' :=
      { hZ := hZ'_v
        htodo := htodo'_v
        hout := hout'_v
        hU_sub := Set.Subset.trans hi.hU_sub (by rw [hZ'_d]; exact Set.subset_union_left)
        htodo_sub := by rw [hZ'_d]; exact Set.subset_union_right
        hout_eq := hout'_d
        hclosed := by
          intro x hxZ' y hyZ' hynt' hedge
          rw [hZ'_d, Set.mem_union] at hxZ' hyZ'
          have hxZ : x ∉ D.denote Z := fun h => hxZ' (Or.inl h)
          have hxnt' : x ∉ D.denote todo' := fun h => hxZ' (Or.inr h)
          have hyZ : y ∈ D.denote Z := hyZ'.resolve_right hynt'
          by_cases hyt : y ∈ D.denote todo
          · apply hxnt'
            rw [htodo'_d, hpred_d]
            exact ⟨by rw [hi.hout_eq]; exact ⟨Set.mem_univ x, hxZ⟩, y, hyt, hedge⟩
          · exact hi.hclosed x hxZ y hyZ hyt hedge }
    by_cases ht' : R.isEmpty todo' = false
    · simp only [ht', Bool.not_false, ↓reduceIte, Id.run_pure]
      refine ⟨hinv', ?_⟩
      change measure _ < measure _
      dsimp only [measure]
      simp only [hne, ht', Bool.false_eq_true, ↓reduceIte]
      have hlt : (D.denote outside').ncard < (D.denote outside).ncard := by
        rw [D.diff_denote _ _ hi.hout htodo'_v]
        exact ncard_sdiff_lt_of_nonempty (D.denote_finite outside hi.hout)
          htodo'_sub_out ((D.isEmpty_false_iff htodo'_v).mp ht')
      omega
    · have ht'_t : R.isEmpty todo' = true := Bool.eq_true_of_not_eq_false ht'
      simp only [ht'_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      refine ⟨hinv', ?_⟩
      change measure _ < measure _
      dsimp only [measure]
      simp only [hne, ht'_t, Bool.false_eq_true, ↓reduceIte]
      have ht'_e : D.denote todo' = ∅ := (D.isEmpty_iff htodo'_v).mp ht'_t
      rw [D.diff_denote _ _ hi.hout htodo'_v, ht'_e, Set.sdiff_empty]
      omega
  · have hne_t : R.isEmpty todo = true := Bool.eq_true_of_not_eq_false hne
    simp only [hne_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    exact hi.finish hne_t

private structure ChainingDeadInv {R : SetOps S} {α : Player} (D : DeadModel V R α)
    (Z₀ todo₀ Z outside frontier : S) : Prop where
  hZ : D.Valid Z
  hout : D.Valid outside
  hfront : D.Valid frontier
  hZ₀_sub : D.denote Z₀ ⊆ D.denote Z
  hfront_eq : D.denote frontier = D.denote todo₀ ∪ (D.denote Z \ D.denote Z₀)
  hout_eq : D.denote outside = Set.univ \ D.denote Z

private theorem DeadModel.attrChaining_dead_spec {R : SetOps S} {α : Player}
    (D : DeadModel V R α) {U : S} (hU : D.Valid U) :
    let dead := (attrChaining R R.allVertices α.opp U R.empty).1
    D.Valid dead ∧ D.denote U ⊆ D.denote dead ∧
      ∀ x y, D.edge x y → y ∈ D.denote dead → x ∈ D.denote dead := by
  unfold attrChaining
  dsimp only [Id.run_bind, Id.run_pure]
  let measure : S × S × S × List S → ℕ :=
    fun s => (D.denote s.2.2.1).ncard + if R.isEmpty s.2.1 then 0 else 1
  refine MercLib.Util.whileInduction _
    (InvImage.wf measure Nat.lt_wfRel.wf)
    (fun s => DeadInv D U s.1 s.2.1 s.2.2.1)
    (fun s => D.Valid s.1 ∧ D.denote U ⊆ D.denote s.1 ∧
      ∀ x y, D.edge x y → y ∈ D.denote s.1 → x ∈ D.denote s.1)
    ?_ (U, U, R.diff R.allVertices U, [U]) (DeadInv.init D hU)
  rintro ⟨Z₀, todo₀, outside₀, layers₀⟩ hi
  dsimp only at hi
  by_cases hne : R.isEmpty todo₀ = false
  · simp only [hne, Bool.not_false, ↓reduceIte, Id.run_bind]
    let innerBody : Fin R.numGroups → (S × S × List S × S) → Id (ForInStep (S × S × List S × S)) :=
      fun g r =>
        let added := R.preGroup g (R.inter r.2.1 (R.playerSet α.opp)) r.2.2.2
        if (!R.isEmpty added) = true then
          pure (ForInStep.yield
            (R.union r.1 added, R.diff r.2.1 added, r.2.2.1 ++ [added], R.union r.2.2.2 added))
        else
          pure (ForInStep.yield r)
    have hinner_init : ChainingDeadInv D Z₀ todo₀ Z₀ outside₀ todo₀ :=
      { hZ := hi.hZ
        hout := hi.hout
        hfront := hi.htodo
        hZ₀_sub := Set.Subset.rfl
        hfront_eq := by simp
        hout_eq := hi.hout_eq }
    have hinner_step : ∀ (g : Fin R.numGroups) (r : S × S × List S × S),
        ChainingDeadInv D Z₀ todo₀ r.1 r.2.1 r.2.2.2 →
        let r' := (innerBody g r).run.value
        ChainingDeadInv D Z₀ todo₀ r'.1 r'.2.1 r'.2.2.2 ∧
        D.denote r'.2.1 ⊆ D.denote r.2.1 ∧
        (∀ x ∈ D.denote r'.2.1, ∀ y ∈ D.denote todo₀, ¬ D.groupEdge g x y) := by
      rintro g ⟨Z, outside, layers, frontier⟩ hci
      dsimp only [innerBody]
      have hαC_v : D.Valid (R.inter outside (R.playerSet α.opp)) :=
        D.inter_valid _ _ hci.hout D.playerSet_opp_valid
      have hαC_d : D.denote (R.inter outside (R.playerSet α.opp)) = D.denote outside := by
        rw [D.inter_denote _ _ hci.hout D.playerSet_opp_valid, D.playerSet_opp_denote, Set.inter_univ]
      set added := R.preGroup g (R.inter outside (R.playerSet α.opp)) frontier
      have hadd_v : D.Valid added := D.preGroup_valid g _ frontier hαC_v hci.hfront
      have hadd_d : D.denote added =
          {x ∈ D.denote outside | ∃ y ∈ D.denote frontier, D.groupEdge g x y} := by
        rw [D.preGroup_denote g _ frontier hαC_v hci.hfront, hαC_d]
      have htodo_sub_front : D.denote todo₀ ⊆ D.denote frontier := by
        rw [hci.hfront_eq]; exact Set.subset_union_left
      by_cases ha : R.isEmpty added = false
      · simp only [ha, Bool.not_false, ↓reduceIte, Id.run_pure, ForInStep.value]
        have hZ'_v : D.Valid (R.union Z added) := D.union_valid _ _ hci.hZ hadd_v
        have hZ'_d : D.denote (R.union Z added) = D.denote Z ∪ D.denote added :=
          D.union_denote _ _ hci.hZ hadd_v
        have hout'_v : D.Valid (R.diff outside added) := D.diff_valid _ _ hci.hout hadd_v
        have hout'_d : D.denote (R.diff outside added) = D.denote outside \ D.denote added :=
          D.diff_denote _ _ hci.hout hadd_v
        have hfr'_v : D.Valid (R.union frontier added) := D.union_valid _ _ hci.hfront hadd_v
        have hfr'_d : D.denote (R.union frontier added) = D.denote frontier ∪ D.denote added :=
          D.union_denote _ _ hci.hfront hadd_v
        have hdisj_Z : Disjoint (D.denote Z) (D.denote added) := by
          rw [Set.disjoint_left]
          intro x hxZ hxa
          rw [hadd_d] at hxa
          have hxout := hxa.1
          rw [hci.hout_eq] at hxout
          exact hxout.2 hxZ
        refine ⟨{
          hZ := hZ'_v
          hout := hout'_v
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
            ext x; simp },
          by rw [hout'_d]; exact Set.sdiff_subset,
          fun x hxout' y hyt hge => by
            rw [hout'_d] at hxout'
            apply hxout'.2
            rw [hadd_d]
            exact ⟨hxout'.1, y, htodo_sub_front hyt, hge⟩⟩
      · have ha_t : R.isEmpty added = true := Bool.eq_true_of_not_eq_false ha
        simp only [ha_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure, ForInStep.value]
        have ha_e : D.denote added = ∅ := (D.isEmpty_iff hadd_v).mp ha_t
        refine ⟨hci, Set.Subset.rfl, fun x hxout y hyt hge => ?_⟩
        have hmem : x ∈ D.denote added := by
          rw [hadd_d]; exact ⟨hxout, y, htodo_sub_front hyt, hge⟩
        rw [ha_e] at hmem
        exact hmem
    have hinner := MercLib.Util.forInList_mem_induction innerBody
      (fun r => ChainingDeadInv D Z₀ todo₀ r.1 r.2.1 r.2.2.2)
      (fun r r' => D.denote r'.2.1 ⊆ D.denote r.2.1)
      (fun g r => ∀ x ∈ D.denote r.2.1, ∀ y ∈ D.denote todo₀, ¬ D.groupEdge g x y)
      (fun g r => by dsimp only [innerBody]; split_ifs <;> rfl)
      (fun g r h => ⟨(hinner_step g r h).1, (hinner_step g r h).2.1⟩)
      (fun g r h => (hinner_step g r h).2.2)
      (fun g r r' hQ hsub x hx => hQ x (hsub hx))
      (List.finRange R.numGroups) (Z₀, outside₀, layers₀, todo₀) hinner_init
    have hinner_inv : ChainingDeadInv D Z₀ todo₀
        (forIn (m := Id) (List.finRange R.numGroups) (Z₀, outside₀, layers₀, todo₀) innerBody).run.1
        (forIn (m := Id) (List.finRange R.numGroups) (Z₀, outside₀, layers₀, todo₀) innerBody).run.2.1
        (forIn (m := Id) (List.finRange R.numGroups) (Z₀, outside₀, layers₀, todo₀) innerBody).run.2.2.2 :=
      MercLib.Util.forInList_induction innerBody
        (fun r => ChainingDeadInv D Z₀ todo₀ r.1 r.2.1 r.2.2.2)
        (fun g r h => (hinner_step g r h).1)
        (List.finRange R.numGroups) (Z₀, outside₀, layers₀, todo₀) hinner_init
    generalize hr_eq : (forIn (m := Id) (List.finRange R.numGroups)
        (Z₀, outside₀, layers₀, todo₀) innerBody).run = r₁ at hinner hinner_inv ⊢
    rcases r₁ with ⟨Z₁, outside₁, layers₁, frontier₁⟩
    dsimp only at hinner hinner_inv ⊢
    rw [player_opp_opp]
    have hoppC_v : D.Valid (R.diff (R.inter outside₁ (R.playerSet α)) R.empty) :=
      D.diff_valid _ _ (D.inter_valid _ _ hinner_inv.hout D.playerSet_α_valid) D.empty_valid
    have hoppC_e : D.denote (R.diff (R.inter outside₁ (R.playerSet α)) R.empty) = ∅ := by
      rw [D.diff_denote _ _ (D.inter_valid _ _ hinner_inv.hout D.playerSet_α_valid) D.empty_valid,
        D.inter_denote _ _ hinner_inv.hout D.playerSet_α_valid, D.playerSet_α_denote,
        Set.inter_empty, Set.empty_sdiff]
    obtain ⟨hfor0_v, hfor0_d⟩ := D.pre_spec hoppC_v hinner_inv.hfront
    have hfor0_e : D.denote (R.pre (R.diff (R.inter outside₁ (R.playerSet α)) R.empty) frontier₁) = ∅ := by
      rw [hfor0_d, hoppC_e]; ext x; simp
    obtain ⟨hfor_v, hfor_e⟩ := D.filterForced_empty hfor0_v hfor0_e hinner_inv.hout
    set forced := (forIn (m := Id) (List.finRange R.numGroups)
      (R.pre (R.diff (R.inter outside₁ (R.playerSet α)) R.empty) frontier₁)
      (fun g r => pure (ForInStep.yield (R.diff r (R.preGroup g r outside₁))))).run
    have hfor_empty : R.isEmpty forced = true := (D.isEmpty_iff hfor_v).mpr hfor_e
    simp only [hfor_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    set todo' := R.diff frontier₁ todo₀
    have htodo'_v : D.Valid todo' := D.diff_valid _ _ hinner_inv.hfront hi.htodo
    have htodo'_d : D.denote todo' = D.denote Z₁ \ D.denote Z₀ := by
      rw [D.diff_denote _ _ hinner_inv.hfront hi.htodo, hinner_inv.hfront_eq]
      ext x
      simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨hx | ⟨hxZ₁, hxZ₀⟩, hxt⟩
        · exact absurd hx hxt
        · exact ⟨hxZ₁, hxZ₀⟩
      · rintro ⟨hxZ₁, hxZ₀⟩
        exact ⟨Or.inr ⟨hxZ₁, hxZ₀⟩, fun hxt => hxZ₀ (hi.htodo_sub hxt)⟩
    have hout₁_eq_diff : D.denote outside₁ = D.denote outside₀ \ D.denote todo' := by
      rw [hinner_inv.hout_eq, hi.hout_eq, htodo'_d]
      ext x; simp only [Set.mem_sdiff, Set.mem_univ, true_and]
      have := hinner_inv.hZ₀_sub (a := x)
      tauto
    have htodo'_sub_out₀ : D.denote todo' ⊆ D.denote outside₀ := by
      rw [htodo'_d, hi.hout_eq]
      intro x hx
      exact ⟨Set.mem_univ x, hx.2⟩
    have hinv' : DeadInv D U Z₁ todo' outside₁ :=
      { hZ := hinner_inv.hZ
        htodo := htodo'_v
        hout := hinner_inv.hout
        hU_sub := Set.Subset.trans hi.hU_sub hinner_inv.hZ₀_sub
        htodo_sub := by rw [htodo'_d]; exact Set.sdiff_subset
        hout_eq := hinner_inv.hout_eq
        hclosed := by
          intro x hxZ₁ y hyZ₁ hynt' hedge
          rw [htodo'_d, Set.mem_sdiff] at hynt'
          have hyZ₀ : y ∈ D.denote Z₀ := by by_contra h; exact hynt' ⟨hyZ₁, h⟩
          have hxZ₀ : x ∉ D.denote Z₀ := fun h => hxZ₁ (hinner_inv.hZ₀_sub h)
          by_cases hyt : y ∈ D.denote todo₀
          · obtain ⟨g, hge⟩ := (D.edge_eq x y).1 hedge
            exact hinner.2 g (List.mem_finRange g) x
              (by rw [hinner_inv.hout_eq]; exact ⟨Set.mem_univ x, hxZ₁⟩) y hyt hge
          · exact hi.hclosed x hxZ₀ y hyZ₀ hyt hedge }
    refine ⟨hinv', ?_⟩
    change measure _ < measure _
    dsimp only [measure]
    by_cases ht' : R.isEmpty todo' = false
    · simp only [hne, ht', Bool.false_eq_true, ↓reduceIte]
      have hlt : (D.denote outside₁).ncard < (D.denote outside₀).ncard := by
        rw [hout₁_eq_diff]
        exact ncard_sdiff_lt_of_nonempty (D.denote_finite outside₀ hi.hout)
          htodo'_sub_out₀ ((D.isEmpty_false_iff htodo'_v).mp ht')
      omega
    · have ht'_t : R.isEmpty todo' = true := Bool.eq_true_of_not_eq_false ht'
      simp only [hne, ht'_t, Bool.false_eq_true, ↓reduceIte]
      have ht'_e : D.denote todo' = ∅ := (D.isEmpty_iff htodo'_v).mp ht'_t
      rw [hout₁_eq_diff, ht'_e, Set.sdiff_empty]
      omega
  · have hne_t : R.isEmpty todo₀ = true := Bool.eq_true_of_not_eq_false hne
    simp only [hne_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    exact hi.finish hne_t

private def restrictOpsDeadModel (G : Game V) (O : SetOps S) (M : SetModel V G O)
    (α : Player) (pieces : List (List S))
    (hpieces : ∀ piece ∈ pieces, ∀ L ∈ piece, M.Valid L) :
    DeadModel V (restrictOps O α pieces) α where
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
  allVertices_valid := M.allVertices_valid
  allVertices_denote := M.allVertices_denote
  playerSet_opp_valid := by simp [restrictOps, player_opp_ne, M.allVertices_valid]
  playerSet_opp_denote := by simp [restrictOps, player_opp_ne, M.allVertices_denote]
  playerSet_α_valid := by simp [restrictOps, M.empty_valid]
  playerSet_α_denote := by simp [restrictOps, M.empty_denote]
  edge := edgeRes G O M α pieces
  groupEdge := groupEdgeRes G O M α pieces
  edge_eq := edgeRes_iff_exists_group G O M α pieces
  preGroup_valid := fun g u v hu hv => (preGroupRestricted_spec G O M α pieces g u v hpieces hu hv).1
  preGroup_denote := fun g u v hu hv => (preGroupRestricted_spec G O M α pieces g u v hpieces hu hv).2

private theorem while_eq_of_step_eq {σ : Type*} (f₁ f₂ : Unit → σ → Id (ForInStep σ))
    {r : σ → σ → Prop} (hwf : WellFounded r) (Inv : σ → Prop)
    (hstep : ∀ s, Inv s →
      (f₁ () s).run = (f₂ () s).run ∧
      match (f₂ () s).run with
      | .done _ => True
      | .yield s' => Inv s' ∧ r s' s) :
    ∀ s, Inv s → (forIn Lean.Loop.mk s f₁).run = (forIn Lean.Loop.mk s f₂).run := by
  intro s
  induction s using hwf.induction with
  | _ s ih =>
    intro hs
    rw [MercLib.Util.loop_unfold, MercLib.Util.loop_unfold]
    obtain ⟨heq, hinv⟩ := hstep s hs
    change f₁ () s = f₂ () s at heq
    rw [heq]
    revert hinv
    cases f₂ () s with
    | done _ => intro _; rfl
    | yield s' => intro ⟨hi, hr⟩; exact ih s' hr hi

private theorem forInList_eq_of_step_eq {α σ : Type*} (f₁ f₂ : α → σ → Id (ForInStep σ))
    (Inv : σ → Prop)
    (hstep : ∀ a s, Inv s →
      (f₁ a s).run = (f₂ a s).run ∧ Inv (f₂ a s).run.value) :
    ∀ (l : List α) (s : σ), Inv s →
      (forIn l s f₁).run = (forIn l s f₂).run ∧ Inv (forIn l s f₂).run
  | [], _, hs => ⟨rfl, hs⟩
  | a :: l, s, hs => by
    rw [List.forIn_cons, List.forIn_cons]
    obtain ⟨heq, hinv⟩ := hstep a s hs
    change f₁ a s = f₂ a s at heq
    rw [heq]
    revert hinv
    cases f₂ a s with
    | done s' => intro h; exact ⟨rfl, h⟩
    | yield s' => intro h; exact forInList_eq_of_step_eq f₁ f₂ Inv hstep l s' h

private theorem controlPredecessors_override_eq (R : SetOps S) (ps : Player → S)
    (prs : List (ℕ × S)) (p : Player) (todo u outside incomplete : S)
    (h1 : R.inter u (R.playerSet p) = R.inter u (ps p))
    (h2 : R.inter u (R.playerSet p.opp) = R.inter u (ps p.opp)) :
    controlPredecessors R p todo u outside incomplete =
      controlPredecessors { R with playerSet := ps, prios := prs } p todo u outside incomplete := by
  unfold controlPredecessors
  dsimp only
  rw [h1, h2]
  rfl

private theorem attrFrontier_override_eq {T : Type*} (G_T : Game T)
    (R : SetOps S) (ps : Player → S) (prs : List (ℕ × S))
    (B : BaseSetModel T G_T { R with playerSet := ps, prios := prs })
    (hinter_ps : ∀ u q, B.Valid u → R.inter u (R.playerSet q) = R.inter u (ps q))
    (X : S) (p : Player) (U : S) (hX : B.Valid X) (hU : B.Valid U) :
    let R_T : SetOps S := { R with playerSet := ps, prios := prs }
    attrFrontier R X p U R.empty = attrFrontier R_T X p U R_T.empty ∧
      B.Valid (attrFrontier R_T X p U R_T.empty).1 := by
  let R_T : SetOps S := { R with playerSet := ps, prios := prs }
  unfold attrFrontier
  dsimp only [Id.run_bind, Id.run_pure]
  let measure : S × S × S × List S → ℕ :=
    fun s => (B.denote s.2.2.1).ncard + if R_T.isEmpty s.2.1 then 0 else 1
  let Inv : S × S × S × List S → Prop :=
    fun s => B.Valid s.1 ∧ B.Valid s.2.1 ∧ B.Valid s.2.2.1
  let bodyOf : SetOps S → Unit → (S × S × S × List S) → Id (ForInStep (S × S × S × List S)) :=
    fun O _ s =>
      if (!O.isEmpty s.2.1) = true then
        let pred := controlPredecessors O p s.2.1 s.2.2.1 s.2.2.1 O.empty
        let todo' := O.diff pred s.1
        if (!O.isEmpty todo') = true then
          pure (ForInStep.yield (O.union s.1 todo', todo', O.diff s.2.2.1 todo', s.2.2.2 ++ [todo']))
        else
          pure (ForInStep.yield (O.union s.1 todo', todo', O.diff s.2.2.1 todo', s.2.2.2))
      else pure (ForInStep.done s)
  have hinit : Inv (U, U, R_T.diff X U, [U]) := ⟨hU, hU, B.diff_valid X U hX hU⟩
  have hstep_inv : ∀ s, Inv s →
      match (bodyOf R_T () s).run with
      | .done s' => B.Valid s'.1
      | .yield s' => Inv s' ∧ measure s' < measure s := by
    rintro ⟨Z, todo, outside, layers⟩ ⟨hZ, htodo, hout⟩
    dsimp only [bodyOf] at hZ htodo hout ⊢
    by_cases hne : R_T.isEmpty todo = false
    · simp only [hne, Bool.not_false, ↓reduceIte]
      set pred := controlPredecessors R_T p todo outside outside R_T.empty
      obtain ⟨hpred_v, hpred_d⟩ := B.controlPredecessors_spec p htodo hout hout
      set todo' := R_T.diff pred Z
      have htodo'_v : B.Valid todo' := B.diff_valid _ _ hpred_v hZ
      have htodo'_sub : B.denote todo' ⊆ B.denote outside := by
        rw [B.diff_denote _ _ hpred_v hZ, hpred_d]
        intro x hx; exact hx.1.1
      have hZ'_v : B.Valid (R_T.union Z todo') := B.union_valid _ _ hZ htodo'_v
      have hout'_v : B.Valid (R_T.diff outside todo') := B.diff_valid _ _ hout htodo'_v
      by_cases ht' : R_T.isEmpty todo' = false
      · simp only [ht', Bool.not_false, ↓reduceIte, Id.run_pure]
        refine ⟨⟨hZ'_v, htodo'_v, hout'_v⟩, ?_⟩
        dsimp only [measure]
        simp only [hne, ht', Bool.false_eq_true, ↓reduceIte]
        have hlt : (B.denote (R_T.diff outside todo')).ncard < (B.denote outside).ncard := by
          rw [B.diff_denote _ _ hout htodo'_v]
          exact ncard_sdiff_lt_of_nonempty (B.denote_finite outside hout)
            htodo'_sub ((B.isEmpty_false_iff htodo'_v).mp ht')
        omega
      · have ht'_t : R_T.isEmpty todo' = true := Bool.eq_true_of_not_eq_false ht'
        simp only [ht'_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
        refine ⟨⟨hZ'_v, htodo'_v, hout'_v⟩, ?_⟩
        dsimp only [measure]
        simp only [hne, ht'_t, Bool.false_eq_true, ↓reduceIte]
        have ht'_e : B.denote todo' = ∅ := (B.isEmpty_iff htodo'_v).mp ht'_t
        rw [B.diff_denote _ _ hout htodo'_v, ht'_e, Set.sdiff_empty]
        omega
    · have hne_t : R_T.isEmpty todo = true := Bool.eq_true_of_not_eq_false hne
      simp only [hne_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      exact hZ
  have hwf : WellFounded (fun s' s => measure s' < measure s) :=
    InvImage.wf measure Nat.lt_wfRel.wf
  have hval : B.Valid (forIn Lean.Loop.mk (U, U, R_T.diff X U, [U]) (bodyOf R_T)).run.1 :=
    MercLib.Util.whileInduction (bodyOf R_T) hwf Inv (fun s => B.Valid s.1)
      (fun s hs => by
        have h := hstep_inv s hs
        revert h
        cases (bodyOf R_T () s).run <;> exact id)
      _ hinit
  have heq_loop := while_eq_of_step_eq (bodyOf R) (bodyOf R_T) hwf Inv
    (fun s hs => by
      refine ⟨?_, ?_⟩
      · have hc := controlPredecessors_override_eq R ps prs p s.2.1 s.2.2.1 s.2.2.1 R.empty
          (hinter_ps s.2.2.1 p hs.2.2) (hinter_ps s.2.2.1 p.opp hs.2.2)
        dsimp only [bodyOf]
        rw [hc]
        rfl
      · have hsi := hstep_inv s hs
        revert hsi
        cases (bodyOf R_T () s).run with
        | done _ => intro _; trivial
        | yield _ => exact id)
    (U, U, R.diff X U, [U]) hinit
  exact ⟨congrArg (fun s => (s.1, s.2.2.2)) heq_loop, hval⟩

private structure ChainingEqInnerInv {T : Type*} {G_T : Game T} {O : SetOps S}
    (B : BaseSetModel T G_T O) (X Z₀ todo₀ Z outside frontier : S) : Prop where
  hZ : B.Valid Z
  hout : B.Valid outside
  hfront : B.Valid frontier
  hZ₀_sub : B.denote Z₀ ⊆ B.denote Z
  hZ_diff_sub : B.denote Z \ B.denote Z₀ ⊆ B.denote X
  hfront_eq : B.denote frontier = B.denote todo₀ ∪ (B.denote Z \ B.denote Z₀)
  hout_eq : B.denote outside = B.denote X \ B.denote Z

private theorem attrChaining_override_eq {T : Type*} (G_T : Game T)
    (R : SetOps S) (ps : Player → S) (prs : List (ℕ × S))
    (B : BaseSetModel T G_T { R with playerSet := ps, prios := prs })
    (hinter_ps : ∀ u q, B.Valid u → R.inter u (R.playerSet q) = R.inter u (ps q))
    (X : S) (p : Player) (U : S) (hX : B.Valid X) (hU : B.Valid U) :
    let R_T : SetOps S := { R with playerSet := ps, prios := prs }
    attrChaining R X p U R.empty = attrChaining R_T X p U R_T.empty ∧
      B.Valid (attrChaining R_T X p U R_T.empty).1 := by
  let R_T : SetOps S := { R with playerSet := ps, prios := prs }
  unfold attrChaining
  dsimp only [Id.run_bind, Id.run_pure]
  let measure : S × S × S × List S → ℕ :=
    fun s => (B.denote s.2.2.1).ncard + if R_T.isEmpty s.2.1 then 0 else 1
  let Inv : S × S × S × List S → Prop :=
    fun s => B.Valid s.1 ∧ B.Valid s.2.1 ∧ B.Valid s.2.2.1 ∧
      B.denote s.2.1 ⊆ B.denote s.1 ∧ B.denote s.2.2.1 = B.denote X \ B.denote s.1
  have hinit : Inv (U, U, R_T.diff X U, [U]) :=
    ⟨hU, hU, B.diff_valid X U hX hU, Set.Subset.rfl, B.diff_denote X U hX hU⟩
  let bodyOf : SetOps S → Unit → (S × S × S × List S) → Id (ForInStep (S × S × S × List S)) :=
    fun O _ s =>
      if (!O.isEmpty s.2.1) = true then do
        let r ← forIn (List.finRange O.numGroups) (s.1, s.2.2.1, s.2.2.2, s.2.1) fun g r =>
          let added := O.preGroup g (O.inter r.2.1 (O.playerSet p)) r.2.2.2
          if (!O.isEmpty added) = true then
            pure (ForInStep.yield
              (O.union r.1 added, O.diff r.2.1 added, r.2.2.1 ++ [added], O.union r.2.2.2 added))
          else
            pure (ForInStep.yield r)
        let oppCands := O.diff (O.inter r.2.1 (O.playerSet p.opp)) O.empty
        let forced ← forIn (List.finRange O.numGroups) (O.pre oppCands r.2.2.2) fun g f =>
          pure (ForInStep.yield (O.diff f (O.preGroup g f r.2.1)))
        if (!O.isEmpty forced) = true then
          pure (ForInStep.yield
            (O.union r.1 forced, O.diff (O.union r.2.2.2 forced) s.2.1,
              O.diff r.2.1 forced, r.2.2.1 ++ [forced]))
        else
          pure (ForInStep.yield (r.1, O.diff r.2.2.2 s.2.1, r.2.1, r.2.2.1))
      else
        pure (ForInStep.done s)
  have hstep_both : ∀ s, Inv s →
      (bodyOf R () s).run = (bodyOf R_T () s).run ∧
      match (bodyOf R_T () s).run with
      | .done s' => B.Valid s'.1
      | .yield s' => Inv s' ∧ measure s' < measure s := by
    rintro ⟨Z₀, todo₀, outside₀, layers₀⟩ ⟨hZ₀, htodo₀, hout₀, htodo₀_sub, hout₀_eq⟩
    dsimp only at hZ₀ htodo₀ hout₀ htodo₀_sub hout₀_eq
    by_cases hne : R_T.isEmpty todo₀ = false
    · have hne_R : R.isEmpty todo₀ = false := hne
      have hinner_init : ChainingEqInnerInv B X Z₀ todo₀ Z₀ outside₀ todo₀ :=
        { hZ := hZ₀, hout := hout₀, hfront := htodo₀, hZ₀_sub := Set.Subset.rfl,
          hZ_diff_sub := by simp, hfront_eq := by simp, hout_eq := hout₀_eq }
      let ibR : Fin R.numGroups → (S × S × List S × S) →
          Id (ForInStep (S × S × List S × S)) :=
        fun g r =>
          let added := R.preGroup g (R.inter r.2.1 (R.playerSet p)) r.2.2.2
          if (!R.isEmpty added) = true then
            pure (ForInStep.yield
              (R.union r.1 added, R.diff r.2.1 added, r.2.2.1 ++ [added], R.union r.2.2.2 added))
          else
            pure (ForInStep.yield r)
      let ibT : Fin R_T.numGroups → (S × S × List S × S) →
          Id (ForInStep (S × S × List S × S)) :=
        fun g r =>
          let added := R_T.preGroup g (R_T.inter r.2.1 (R_T.playerSet p)) r.2.2.2
          if (!R_T.isEmpty added) = true then
            pure (ForInStep.yield
              (R_T.union r.1 added, R_T.diff r.2.1 added, r.2.2.1 ++ [added], R_T.union r.2.2.2 added))
          else
            pure (ForInStep.yield r)
      have hinner_both := forInList_eq_of_step_eq ibR ibT
        (fun r => ChainingEqInnerInv B X Z₀ todo₀ r.1 r.2.1 r.2.2.2)
        (fun g ⟨Z, outside, layers, frontier⟩ hci => by
          dsimp only at hci
          refine ⟨?_, ?_⟩
          · dsimp only [ibR, ibT]
            have hps := hinter_ps outside p hci.hout
            change (if (!R.isEmpty (R.preGroup g (R.inter outside (R.playerSet p)) frontier)) = true then _ else _) = _
            rw [hps]
            rfl
          · dsimp only [ibT]
            have hαC_v : B.Valid (R_T.inter outside (R_T.playerSet p)) :=
              B.inter_valid _ _ hci.hout (B.playerSet_valid p)
            set added := R_T.preGroup g (R_T.inter outside (R_T.playerSet p)) frontier
            have hadd_v : B.Valid added := B.preGroup_valid g _ frontier hαC_v hci.hfront
            have hadd_sub : B.denote added ⊆ B.denote outside := by
              rw [B.preGroup_denote g _ frontier hαC_v hci.hfront,
                B.inter_denote _ _ hci.hout (B.playerSet_valid p)]
              intro x hx; exact hx.1.1
            by_cases ha : R_T.isEmpty added = false
            · simp only [ha, Bool.not_false, ↓reduceIte, Id.run_pure, ForInStep.value]
              have hZ'_v : B.Valid (R_T.union Z added) := B.union_valid _ _ hci.hZ hadd_v
              have hZ'_d : B.denote (R_T.union Z added) = B.denote Z ∪ B.denote added :=
                B.union_denote _ _ hci.hZ hadd_v
              have hout'_v : B.Valid (R_T.diff outside added) := B.diff_valid _ _ hci.hout hadd_v
              have hout'_d : B.denote (R_T.diff outside added) = B.denote outside \ B.denote added :=
                B.diff_denote _ _ hci.hout hadd_v
              have hfr'_v : B.Valid (R_T.union frontier added) := B.union_valid _ _ hci.hfront hadd_v
              have hfr'_d : B.denote (R_T.union frontier added) = B.denote frontier ∪ B.denote added :=
                B.union_denote _ _ hci.hfront hadd_v
              have hdisj : Disjoint (B.denote Z) (B.denote added) := by
                rw [Set.disjoint_left]
                intro x hxZ hxa
                have hxout := hadd_sub hxa
                rw [hci.hout_eq] at hxout
                exact hxout.2 hxZ
              exact {
                hZ := hZ'_v
                hout := hout'_v
                hfront := hfr'_v
                hZ₀_sub := Set.Subset.trans hci.hZ₀_sub (by rw [hZ'_d]; exact Set.subset_union_left)
                hZ_diff_sub := by
                  rw [hZ'_d]
                  rintro x ⟨hxZ | hxa, hxZ₀⟩
                  · exact hci.hZ_diff_sub ⟨hxZ, hxZ₀⟩
                  · have hxout := hadd_sub hxa
                    rw [hci.hout_eq] at hxout
                    exact hxout.1
                hfront_eq := by
                  rw [hfr'_d, hci.hfront_eq, hZ'_d]
                  ext x; simp only [Set.mem_union, Set.mem_sdiff]
                  constructor
                  · rintro ((hx | ⟨hxZ, hxZ₀⟩) | hxa)
                    · exact Or.inl hx
                    · exact Or.inr ⟨Or.inl hxZ, hxZ₀⟩
                    · exact Or.inr ⟨Or.inr hxa, fun hxZ₀ =>
                        Set.disjoint_left.mp hdisj (hci.hZ₀_sub hxZ₀) hxa⟩
                  · rintro (hx | ⟨hxZ | hxa, hxZ₀⟩)
                    · exact Or.inl (Or.inl hx)
                    · exact Or.inl (Or.inr ⟨hxZ, hxZ₀⟩)
                    · exact Or.inr hxa
                hout_eq := by
                  rw [hout'_d, hci.hout_eq, hZ'_d]
                  ext x; simp only [Set.mem_sdiff, Set.mem_union]; tauto }
            · have ha_t : R_T.isEmpty added = true := Bool.eq_true_of_not_eq_false ha
              simp only [ha_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure,
                ForInStep.value]
              exact hci)
        (List.finRange R.numGroups) (Z₀, outside₀, layers₀, todo₀) hinner_init
      obtain ⟨hinner_eq, hinner_inv⟩ := hinner_both
      dsimp only [bodyOf]
      simp only [hne, hne_R, Bool.not_false, ↓reduceIte, Id.run_bind]
      change (let r := (forIn (m := Id) (List.finRange R.numGroups) (Z₀, outside₀, layers₀, todo₀) ibR).run;
        let oppCands := R.diff (R.inter r.2.1 (R.playerSet p.opp)) R.empty
        let forced := (forIn (m := Id) (List.finRange R.numGroups) (R.pre oppCands r.2.2.2) fun g f =>
          pure (ForInStep.yield (R.diff f (R.preGroup g f r.2.1)))).run
        if (!R.isEmpty forced) = true then
          ForInStep.yield (R.union r.1 forced, R.diff (R.union r.2.2.2 forced) todo₀,
            R.diff r.2.1 forced, r.2.2.1 ++ [forced])
        else
          ForInStep.yield (r.1, R.diff r.2.2.2 todo₀, r.2.1, r.2.2.1)) =
        (let r := (forIn (m := Id) (List.finRange R_T.numGroups) (Z₀, outside₀, layers₀, todo₀) ibT).run;
        let oppCands := R_T.diff (R_T.inter r.2.1 (R_T.playerSet p.opp)) R_T.empty
        let forced := (forIn (m := Id) (List.finRange R_T.numGroups) (R_T.pre oppCands r.2.2.2) fun g f =>
          pure (ForInStep.yield (R_T.diff f (R_T.preGroup g f r.2.1)))).run
        if (!R_T.isEmpty forced) = true then
          ForInStep.yield (R_T.union r.1 forced, R_T.diff (R_T.union r.2.2.2 forced) todo₀,
            R_T.diff r.2.1 forced, r.2.2.1 ++ [forced])
        else
          ForInStep.yield (r.1, R_T.diff r.2.2.2 todo₀, r.2.1, r.2.2.1)) ∧
        match (let r := (forIn (m := Id) (List.finRange R_T.numGroups) (Z₀, outside₀, layers₀, todo₀) ibT).run;
          let oppCands := R_T.diff (R_T.inter r.2.1 (R_T.playerSet p.opp)) R_T.empty
          let forced := (forIn (m := Id) (List.finRange R_T.numGroups) (R_T.pre oppCands r.2.2.2) fun g f =>
            pure (ForInStep.yield (R_T.diff f (R_T.preGroup g f r.2.1)))).run
          if (!R_T.isEmpty forced) = true then
            ForInStep.yield (R_T.union r.1 forced, R_T.diff (R_T.union r.2.2.2 forced) todo₀,
              R_T.diff r.2.1 forced, r.2.2.1 ++ [forced])
          else
            ForInStep.yield (r.1, R_T.diff r.2.2.2 todo₀, r.2.1, r.2.2.1)) with
        | .done s' => B.Valid s'.1
        | .yield s' => Inv s' ∧ measure s' < measure (Z₀, todo₀, outside₀, layers₀)
      rw [hinner_eq]
      generalize hr₁ : (forIn (m := Id) (List.finRange R_T.numGroups)
        (Z₀, outside₀, layers₀, todo₀) ibT).run = r₁ at hinner_inv ⊢
      rcases r₁ with ⟨Z₁, outside₁, layers₁, frontier₁⟩
      dsimp only at hinner_inv ⊢
      constructor
      · rw [hinter_ps outside₁ p.opp hinner_inv.hout]
        rfl
      · have hoppC_v : B.Valid (R_T.diff (R_T.inter outside₁ (R_T.playerSet p.opp)) R_T.empty) :=
          B.diff_valid _ _ (B.inter_valid _ _ hinner_inv.hout (B.playerSet_valid p.opp)) B.empty_valid
        obtain ⟨hfor0_v, hfor0_d⟩ := B.pre_spec hoppC_v hinner_inv.hfront
        obtain ⟨hfor_v, hfor_d⟩ := B.filterForced_forIn_spec hfor0_v hinner_inv.hout
        set forced := (forIn (m := Id) (List.finRange R_T.numGroups)
          (R_T.pre (R_T.diff (R_T.inter outside₁ (R_T.playerSet p.opp)) R_T.empty) frontier₁)
          (fun g f => pure (ForInStep.yield (R_T.diff f (R_T.preGroup g f outside₁))))).run
        have hfor_sub : B.denote forced ⊆ B.denote outside₁ := by
          rw [hfor_d, hfor0_d, B.diff_denote _ _ (B.inter_valid _ _ hinner_inv.hout
            (B.playerSet_valid p.opp)) B.empty_valid,
            B.inter_denote _ _ hinner_inv.hout (B.playerSet_valid p.opp)]
          intro x hx; exact hx.1.1.1.1
        have finish_step : ∀ (Z₂ outside₂ frontier₂ : S) (layers₂ : List S),
            ChainingEqInnerInv B X Z₀ todo₀ Z₂ outside₂ frontier₂ →
            Inv (Z₂, R_T.diff frontier₂ todo₀, outside₂, layers₂) ∧
            measure (Z₂, R_T.diff frontier₂ todo₀, outside₂, layers₂) <
              measure (Z₀, todo₀, outside₀, layers₀) := by
          intro Z₂ outside₂ frontier₂ layers₂ hci₂
          set todo' := R_T.diff frontier₂ todo₀
          have htodo'_v : B.Valid todo' := B.diff_valid _ _ hci₂.hfront htodo₀
          have htodo'_d : B.denote todo' = B.denote Z₂ \ B.denote Z₀ := by
            rw [B.diff_denote _ _ hci₂.hfront htodo₀, hci₂.hfront_eq]
            ext x; simp only [Set.mem_sdiff, Set.mem_union]
            constructor
            · rintro ⟨hx | ⟨hxZ₂, hxZ₀⟩, hxt⟩
              · exact absurd hx hxt
              · exact ⟨hxZ₂, hxZ₀⟩
            · rintro ⟨hxZ₂, hxZ₀⟩
              exact ⟨Or.inr ⟨hxZ₂, hxZ₀⟩, fun hxt => hxZ₀ (htodo₀_sub hxt)⟩
          have hout₂_eq : B.denote outside₂ = B.denote outside₀ \ B.denote todo' := by
            rw [hci₂.hout_eq, hout₀_eq, htodo'_d]
            ext x; simp only [Set.mem_sdiff]
            have := hci₂.hZ₀_sub (a := x)
            tauto
          have htodo'_sub_out₀ : B.denote todo' ⊆ B.denote outside₀ := by
            rw [htodo'_d, hout₀_eq]
            intro x hx
            exact ⟨hci₂.hZ_diff_sub hx, hx.2⟩
          refine ⟨⟨hci₂.hZ, htodo'_v, hci₂.hout, by rw [htodo'_d]; exact Set.sdiff_subset,
            hci₂.hout_eq⟩, ?_⟩
          dsimp only [measure]
          by_cases ht' : R_T.isEmpty todo' = false
          · simp only [hne, ht', Bool.false_eq_true, ↓reduceIte]
            have hlt : (B.denote outside₂).ncard < (B.denote outside₀).ncard := by
              rw [hout₂_eq]
              exact ncard_sdiff_lt_of_nonempty (B.denote_finite outside₀ hout₀)
                htodo'_sub_out₀ ((B.isEmpty_false_iff htodo'_v).mp ht')
            omega
          · have ht'_t : R_T.isEmpty todo' = true := Bool.eq_true_of_not_eq_false ht'
            simp only [hne, ht'_t, Bool.false_eq_true, ↓reduceIte]
            have ht'_e : B.denote todo' = ∅ := (B.isEmpty_iff htodo'_v).mp ht'_t
            rw [hout₂_eq, ht'_e, Set.sdiff_empty]
            omega
        by_cases hf : R_T.isEmpty forced = false
        · simp only [hf, Bool.not_false, ↓reduceIte]
          have hZ₂_v : B.Valid (R_T.union Z₁ forced) := B.union_valid _ _ hinner_inv.hZ hfor_v
          have hZ₂_d : B.denote (R_T.union Z₁ forced) = B.denote Z₁ ∪ B.denote forced :=
            B.union_denote _ _ hinner_inv.hZ hfor_v
          have hout₂_v : B.Valid (R_T.diff outside₁ forced) := B.diff_valid _ _ hinner_inv.hout hfor_v
          have hout₂_d : B.denote (R_T.diff outside₁ forced) = B.denote outside₁ \ B.denote forced :=
            B.diff_denote _ _ hinner_inv.hout hfor_v
          have hfr₂_v : B.Valid (R_T.union frontier₁ forced) := B.union_valid _ _ hinner_inv.hfront hfor_v
          have hfr₂_d : B.denote (R_T.union frontier₁ forced) = B.denote frontier₁ ∪ B.denote forced :=
            B.union_denote _ _ hinner_inv.hfront hfor_v
          have hdisj : Disjoint (B.denote Z₁) (B.denote forced) := by
            rw [Set.disjoint_left]
            intro x hxZ₁ hxf
            have hxout := hfor_sub hxf
            rw [hinner_inv.hout_eq] at hxout
            exact hxout.2 hxZ₁
          exact finish_step _ _ _ _ {
            hZ := hZ₂_v
            hout := hout₂_v
            hfront := hfr₂_v
            hZ₀_sub := Set.Subset.trans hinner_inv.hZ₀_sub (by rw [hZ₂_d]; exact Set.subset_union_left)
            hZ_diff_sub := by
              rw [hZ₂_d]
              rintro x ⟨hxZ₁ | hxf, hxZ₀⟩
              · exact hinner_inv.hZ_diff_sub ⟨hxZ₁, hxZ₀⟩
              · have hxout := hfor_sub hxf
                rw [hinner_inv.hout_eq] at hxout
                exact hxout.1
            hfront_eq := by
              rw [hfr₂_d, hinner_inv.hfront_eq, hZ₂_d]
              ext x; simp only [Set.mem_union, Set.mem_sdiff]
              constructor
              · rintro ((hx | ⟨hxZ₁, hxZ₀⟩) | hxf)
                · exact Or.inl hx
                · exact Or.inr ⟨Or.inl hxZ₁, hxZ₀⟩
                · exact Or.inr ⟨Or.inr hxf, fun hxZ₀ =>
                    Set.disjoint_left.mp hdisj (hinner_inv.hZ₀_sub hxZ₀) hxf⟩
              · rintro (hx | ⟨hxZ₁ | hxf, hxZ₀⟩)
                · exact Or.inl (Or.inl hx)
                · exact Or.inl (Or.inr ⟨hxZ₁, hxZ₀⟩)
                · exact Or.inr hxf
            hout_eq := by
              rw [hout₂_d, hinner_inv.hout_eq, hZ₂_d]
              ext x; simp only [Set.mem_sdiff, Set.mem_union]; tauto }
        · have hf_t : R_T.isEmpty forced = true := Bool.eq_true_of_not_eq_false hf
          simp only [hf_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact finish_step _ _ _ _ hinner_inv
    · have hne_t : R_T.isEmpty todo₀ = true := Bool.eq_true_of_not_eq_false hne
      have hne_Rt : R.isEmpty todo₀ = true := hne_t
      dsimp only [bodyOf]
      simp only [hne_t, hne_Rt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      exact ⟨trivial, hZ₀⟩
  have hwf : WellFounded (fun s' s => measure s' < measure s) :=
    InvImage.wf measure Nat.lt_wfRel.wf
  have hval : B.Valid (forIn Lean.Loop.mk (U, U, R_T.diff X U, [U]) (bodyOf R_T)).run.1 :=
    MercLib.Util.whileInduction (bodyOf R_T) hwf Inv (fun s => B.Valid s.1)
      (fun s hs => by
        have h := (hstep_both s hs).2
        revert h
        cases (bodyOf R_T () s).run <;> exact id)
      _ hinit
  have heq_loop := while_eq_of_step_eq (bodyOf R) (bodyOf R_T) hwf Inv
    (fun s hs => ⟨(hstep_both s hs).1, by
      have h2 := (hstep_both s hs).2
      revert h2
      cases (bodyOf R_T () s).run with
      | done _ => intro _; trivial
      | yield _ => exact id⟩)
    (U, U, R_T.diff X U, [U]) hinit
  exact ⟨congrArg (fun s => (s.1, s.2.2.2)) heq_loop, hval⟩

private theorem maxPrioBlock_foldl_valid {T : Type*} {G_T : Game T} {O : SetOps S}
    (B : BaseSetModel T G_T O) {X : S} (hX : B.Valid X) :
    ∀ (l : List (ℕ × S)) (best : Option (ℕ × S)),
      (∀ p ∈ l, B.Valid p.2) →
      (∀ d U, best = some (d, U) → B.Valid U) →
      ∀ d U, l.foldl (fun best (c, block) =>
        let U := O.inter X block
        if O.isEmpty U then best
        else match best with
          | none => some (c, U)
          | some (d, _) => if d < c then some (c, U) else best) best = some (d, U) →
        B.Valid U
  | [], best, _, hbest, d, U, h => hbest d U h
  | (c, b) :: l, best, hl, hbest, d, U, h => by
    have hb : B.Valid b := hl (c, b) List.mem_cons_self
    have hl' : ∀ p ∈ l, B.Valid p.2 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have hU : B.Valid (O.inter X b) := B.inter_valid X b hX hb
    simp only [List.foldl_cons] at h
    apply maxPrioBlock_foldl_valid B hX l _ hl' _ d U h
    intro d' U' h'
    split_ifs at h'
    · exact hbest d' U' h'
    · cases best with
      | none => exact (Prod.mk.inj (Option.some.inj h')).2 ▸ hU
      | some p =>
        dsimp only at h'
        split_ifs at h'
        · exact (Prod.mk.inj (Option.some.inj h')).2 ▸ hU
        · exact hbest d' U' h'

private theorem maxPrioBlock_map_eq (O : SetOps S) (total X : S) :
    ∀ (l : List (ℕ × S)) (best : Option (ℕ × S)),
      (∀ p ∈ l, O.inter X p.2 = O.inter X (O.inter total p.2)) →
      l.foldl (fun best (c, block) =>
        let U := O.inter X block
        if O.isEmpty U then best
        else match best with
          | none => some (c, U)
          | some (d, _) => if d < c then some (c, U) else best) best =
      (l.map fun (c, b) => (c, O.inter total b)).foldl (fun best (c, block) =>
        let U := O.inter X block
        if O.isEmpty U then best
        else match best with
          | none => some (c, U)
          | some (d, _) => if d < c then some (c, U) else best) best
  | [], _, _ => rfl
  | (c, b) :: l, best, hl => by
    have hb := hl (c, b) List.mem_cons_self
    have hl' : ∀ p ∈ l, O.inter X p.2 = O.inter X (O.inter total p.2) :=
      fun p hp => hl p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.foldl_cons]
    rw [hb]
    exact maxPrioBlock_map_eq O total X l _ hl'

private theorem zielonkaLayeredAux_override_eq {T : Type*} (G_T : Game T)
    (R : SetOps S) (ps : Player → S) (prs : List (ℕ × S))
    (B : BaseSetModel T G_T { R with playerSet := ps, prios := prs })
    (alg : AttractorAlg) (halg : alg ≠ .saturation)
    (hinter_ps : ∀ u q, B.Valid u → R.inter u (R.playerSet q) = R.inter u (ps q))
    (hmaxPrio : ∀ X, B.Valid X →
      R.maxPrioBlock X = ({ R with playerSet := ps, prios := prs } : SetOps S).maxPrioBlock X)
    (hprios_valid : ∀ p ∈ prs, B.Valid p.2) :
    ∀ (n : ℕ) (X : S), R.card X = n → B.Valid X →
      let R_T : SetOps S := { R with playerSet := ps, prios := prs }
      zielonkaLayeredAux R alg X = zielonkaLayeredAux R_T alg X ∧
        ∀ p, B.Valid ((zielonkaLayeredAux R_T alg X).win p) := by
  let R_T : SetOps S := { R with playerSet := ps, prios := prs }
  have hrunAttr : ∀ (X : S) (p : Player) (U : S), B.Valid X → B.Valid U →
      runAttractor R alg X p U R.empty = runAttractor R_T alg X p U R_T.empty ∧
        B.Valid (runAttractor R_T alg X p U R_T.empty).1 := by
    intro X p U hX hU
    cases alg with
    | frontier => exact attrFrontier_override_eq G_T R ps prs B hinter_ps X p U hX hU
    | chaining => exact attrChaining_override_eq G_T R ps prs B hinter_ps X p U hX hU
    | saturation => exact absurd rfl halg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X hn hX
    dsimp only
    rw [zielonkaLayeredAux, zielonkaLayeredAux]
    by_cases hXe : ({ R with playerSet := ps, prios := prs } : SetOps S).isEmpty X = true
    · have hXe_R : R.isEmpty X = true := hXe
      simp only [hXe, hXe_R, ↓reduceIte]
      exact ⟨rfl, fun _ => B.empty_valid⟩
    · have hXe_R : R.isEmpty X = false := Bool.eq_false_iff.mpr hXe
      have hXe_f : ({ R with playerSet := ps, prios := prs } : SetOps S).isEmpty X = false := hXe_R
      simp only [hXe_R, hXe_f, Bool.false_eq_true, ↓reduceIte]
      rw [hmaxPrio X hX]
      cases hmp : ({ R with playerSet := ps, prios := prs } : SetOps S).maxPrioBlock X with
      | none => exact ⟨rfl, fun _ => B.empty_valid⟩
      | some p =>
        rcases p with ⟨d, U⟩
        dsimp only
        have hU : B.Valid U := maxPrioBlock_foldl_valid B hX prs none hprios_valid
          (fun _ _ h => nomatch h) d U hmp
        set pα := Player.ofPrio d
        obtain ⟨hAttrA_eq, hA_v⟩ := hrunAttr X pα U hX hU
        rw [hAttrA_eq]
        generalize hresA : runAttractor ({ R with playerSet := ps, prios := prs } : SetOps S)
          alg X pα U R.empty = resA at hA_v ⊢
        rcases resA with ⟨A, layersA⟩
        dsimp only at hA_v ⊢
        set rem := R.diff X A
        have hrem_v : B.Valid rem := B.diff_valid X A hX hA_v
        by_cases hlt₁ : R.card rem < R.card X
        · simp only [hlt₁, ↓reduceDIte]
          obtain ⟨hr₁_eq, hr₁_v⟩ := ih (R.card rem) (hn ▸ hlt₁) rem rfl hrem_v
          rw [hr₁_eq]
          set r₁ := zielonkaLayeredAux ({ R with playerSet := ps, prios := prs } : SetOps S) alg rem
          by_cases hEmpty : ({ R with playerSet := ps, prios := prs } : SetOps S).isEmpty (r₁.win pα.opp) = true
          · have hEmpty_R : R.isEmpty (r₁.win pα.opp) = true := hEmpty
            simp only [hEmpty, hEmpty_R, ↓reduceIte]
            have hps_U : R.inter U (R.playerSet pα) = R.inter U (ps pα) :=
              hinter_ps U pα hU
            refine ⟨?_, fun q => by split_ifs <;> [exact hX; exact B.empty_valid]⟩
            rw [hps_U]
          · have hEmpty_R : R.isEmpty (r₁.win pα.opp) = false := Bool.eq_false_iff.mpr hEmpty
            have hEmpty_f : ({ R with playerSet := ps, prios := prs } : SetOps S).isEmpty (r₁.win pα.opp) = false :=
              hEmpty_R
            simp only [hEmpty_R, hEmpty_f, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hAttrB_eq, hB_v⟩ := hrunAttr X pα.opp (r₁.win pα.opp) hX (hr₁_v pα.opp)
            rw [hAttrB_eq]
            generalize hresB : runAttractor ({ R with playerSet := ps, prios := prs } : SetOps S)
              alg X pα.opp (r₁.win pα.opp) R.empty = resB at hB_v ⊢
            rcases resB with ⟨Bset, layersB⟩
            dsimp only at hB_v ⊢
            set rem₂ := R.diff X Bset
            have hrem₂_v : B.Valid rem₂ := B.diff_valid X Bset hX hB_v
            by_cases hlt₂ : R.card rem₂ < R.card X
            · simp only [hlt₂, ↓reduceDIte]
              obtain ⟨hr₂_eq, hr₂_v⟩ := ih (R.card rem₂) (hn ▸ hlt₂) rem₂ rfl hrem₂_v
              rw [hr₂_eq]
              refine ⟨rfl, fun q => by
                split_ifs
                · exact hr₂_v pα
                · exact B.union_valid _ _ (hr₂_v pα.opp) hB_v⟩
            · simp only [hlt₂, ↓reduceDIte]
              exact ⟨rfl, fun _ => B.empty_valid⟩
        · simp only [hlt₁, ↓reduceDIte]
          exact ⟨rfl, fun _ => B.empty_valid⟩

private def verifyAlgOf : AttractorAlg → AttractorAlg
  | .saturation => .chaining
  | other => other

private theorem verifyStrategy_eq (O : SetOps S) (alg : AttractorAlg) (α : Player) (W : S)
    (pieces : List (List S)) :
    verifyStrategy O alg α W pieces =
      let trees := StrategyMoves.build O (O.playerSet α) pieces
      let own := O.playerSet α
      let sinksα := O.diff own (preRestricted O α trees own O.allVertices)
      let restricted := restrictOps O α pieces
      let dead := (runAttractor restricted (verifyAlgOf alg) O.allVertices α.opp sinksα O.empty).1
      let total := O.diff O.allVertices dead
      let escapes := succRestricted O α trees W (O.diff O.allVertices W)
      if !O.isEmpty escapes then false
      else O.isEmpty (O.diff W ((zielonkaLayeredAux restricted (verifyAlgOf alg) total).win α)) := by
  cases alg <;> rfl

theorem verifySound (G : Game V) [Finite V] (O : SetOps S) (M : SetModel V G O)
    (alg : AttractorAlg) (α : Player) (W : S) (pieces : List (List S)) :
    VerifySound G O M alg α W pieces := by
  intro hW hpieces hver
  rw [verifyStrategy_eq] at hver
  dsimp only at hver
  let trees := StrategyMoves.build O (O.playerSet α) pieces
  let own := O.playerSet α
  let sinksα := O.diff own (preRestricted O α trees own O.allVertices)
  let restricted := restrictOps O α pieces
  let verifyAlg : AttractorAlg := verifyAlgOf alg
  let dead := (runAttractor restricted verifyAlg O.allVertices α.opp sinksα O.empty).1
  let total := O.diff O.allVertices dead
  let escapes := succRestricted O α trees W (O.diff O.allVertices W)
  have hverAlg_ne : verifyAlg ≠ .saturation := by cases alg <;> decide
  -- 1. Properties of `sinksα`
  obtain ⟨hsinks_v, hsinks_iff⟩ := sinksα_spec G O M α pieces hpieces
  -- 2. Properties of `dead`
  have hdead : M.Valid dead ∧ M.denote sinksα ⊆ M.denote dead ∧
      ∀ x y, edgeRes G O M α pieces x y → y ∈ M.denote dead → x ∈ M.denote dead := by
    let D := restrictOpsDeadModel G O M α pieces hpieces
    cases alg with
    | frontier => exact D.attrFrontier_dead_spec hsinks_v
    | chaining => exact D.attrChaining_dead_spec hsinks_v
    | saturation => exact D.attrChaining_dead_spec hsinks_v
  obtain ⟨hdead_v, hsinks_dead, hdead_closed⟩ := hdead
  -- 3. `total` and total 1-player game `G_T`
  have htotal_v : M.Valid total := M.diff_valid _ _ M.allVertices_valid hdead_v
  have htotal_d : M.denote total = Set.univ \ M.denote dead := by
    rw [M.diff_denote _ _ M.allVertices_valid hdead_v, M.allVertices_denote]
  let T := {v : V // v ∈ M.denote total}
  let G_T : Game T :=
    { owner := fun _ => α.opp
      edge := fun x y => edgeRes G O M α pieces x.1 y.1
      prio := fun x => G.prio x.1
      total := fun x => by
        have hx_ndead : x.1 ∉ M.denote dead := ((Set.ext_iff.mp htotal_d x.1).mp x.2).2
        have hx_nsinks : x.1 ∉ M.denote sinksα := fun h => hx_ndead (hsinks_dead h)
        obtain ⟨y, hy⟩ := exists_edgeRes_of_not_mem_sinksα G O M α pieces hpieces x.1 hx_nsinks
        have hy_ndead : y ∉ M.denote dead := fun h => hx_ndead (hdead_closed x.1 y hy h)
        exact ⟨⟨y, by rw [htotal_d]; exact ⟨Set.mem_univ y, hy_ndead⟩⟩, hy⟩ }
  -- 4. Restricted `SetOps` `restricted_T` and `BaseSetModel` `B_T`
  let ps_T : Player → S := fun p => if p = α then O.empty else total
  let prs_T : List (ℕ × S) := O.prios.map fun (c, b) => (c, O.inter total b)
  let restricted_T : SetOps S := { restricted with playerSet := ps_T, prios := prs_T }
  let B_T : BaseSetModel T G_T restricted_T :=
    { denote := fun a => Subtype.val ⁻¹' (M.denote a)
      Valid := fun a => M.Valid a ∧ M.denote a ⊆ M.denote total
      denote_finite := fun a _ => Set.toFinite _
      ext := fun a b ha hb => by
        rw [M.ext a b ha.1 hb.1]
        constructor
        · intro h; rw [h]
        · intro h
          ext v
          constructor
          · intro hv
            have hvt : v ∈ M.denote total := ha.2 hv
            have hv' : (⟨v, hvt⟩ : T) ∈ Subtype.val ⁻¹' (M.denote a) := hv
            rw [h] at hv'
            exact hv'
          · intro hv
            have hvt : v ∈ M.denote total := hb.2 hv
            have hv' : (⟨v, hvt⟩ : T) ∈ Subtype.val ⁻¹' (M.denote b) := hv
            rw [← h] at hv'
            exact hv'
      empty_valid := ⟨M.empty_valid, by
        dsimp only [restricted_T, restricted, restrictOps]
        rw [M.empty_denote]; exact Set.empty_subset _⟩
      empty_denote := by
        dsimp only [restricted_T, restricted, restrictOps]
        simp [M.empty_denote]
      union_valid := fun a b ha hb =>
        ⟨M.union_valid _ _ ha.1 hb.1, by
          dsimp only [restricted_T, restricted, restrictOps]
          rw [M.union_denote _ _ ha.1 hb.1]; exact Set.union_subset ha.2 hb.2⟩
      union_denote := fun a b ha hb => by
        dsimp only [restricted_T, restricted, restrictOps]
        rw [M.union_denote _ _ ha.1 hb.1]; rfl
      inter_valid := fun a b ha hb =>
        ⟨M.inter_valid _ _ ha.1 hb.1, by
          dsimp only [restricted_T, restricted, restrictOps]
          rw [M.inter_denote _ _ ha.1 hb.1]; exact Set.Subset.trans Set.inter_subset_left ha.2⟩
      inter_denote := fun a b ha hb => by
        dsimp only [restricted_T, restricted, restrictOps]
        rw [M.inter_denote _ _ ha.1 hb.1]; rfl
      diff_valid := fun a b ha hb =>
        ⟨M.diff_valid _ _ ha.1 hb.1, by
          dsimp only [restricted_T, restricted, restrictOps]
          rw [M.diff_denote _ _ ha.1 hb.1]; exact Set.Subset.trans Set.sdiff_subset ha.2⟩
      diff_denote := fun a b ha hb => by
        dsimp only [restricted_T, restricted, restrictOps]
        rw [M.diff_denote _ _ ha.1 hb.1]; rfl
      playerSet_valid := fun p => by
        dsimp only [restricted_T, ps_T]
        split_ifs
        · exact ⟨M.empty_valid, by rw [M.empty_denote]; exact Set.empty_subset _⟩
        · exact ⟨htotal_v, Set.Subset.rfl⟩
      playerSet_denote := fun p => by
        dsimp only [restricted_T, ps_T, G_T]
        split_ifs with hp
        · subst hp
          ext x
          simp [M.empty_denote, player_opp_ne]
        · ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          exact ⟨fun _ => (player_eq_opp_iff p α).2 hp |>.symm, fun _ => x.2⟩
      groupEdge := fun g x y => groupEdgeRes G O M α pieces g x.1 y.1
      edge_eq := fun x y => edgeRes_iff_exists_group G O M α pieces x.1 y.1
      preGroup_valid := fun g u v hu hv => by
        obtain ⟨hv', hd'⟩ := preGroupRestricted_spec G O M α pieces g u v hpieces hu.1 hv.1
        refine ⟨hv', ?_⟩
        change M.denote (preGroupRestricted _ _ _ _ _ _) ⊆ _
        rw [hd']
        exact fun x hx => hu.2 hx.1
      preGroup_denote := fun g u v hu hv => by
        obtain ⟨_, hd'⟩ := preGroupRestricted_spec G O M α pieces g u v hpieces hu.1 hv.1
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        change x.1 ∈ M.denote (preGroupRestricted _ _ _ _ _ _) ↔ _
        rw [hd']
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxu, y, hyv, hge, hstrat⟩
          exact ⟨hxu, ⟨y, hv.2 hyv⟩, hyv, hge, hstrat⟩
        · rintro ⟨hxu, y, hyv, hge, hstrat⟩
          exact ⟨hxu, y.1, hyv, hge, hstrat⟩ }
  have hcard_T : ∀ a, B_T.Valid a → restricted_T.card a = (B_T.denote a).ncard := by
    intro a ha
    change O.card a = (Subtype.val ⁻¹' (M.denote a)).ncard
    rw [M.card_eq a ha.1]
    have himg : Subtype.val '' (Subtype.val ⁻¹' (M.denote a) : Set T) = M.denote a := by
      ext v
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨ha.2 hv, hv⟩⟩
    rw [← Set.ncard_image_of_injective (Subtype.val ⁻¹' (M.denote a) : Set T) Subtype.val_injective,
      himg]
  have hprios_valid_T : ∀ p ∈ restricted_T.prios, B_T.Valid p.2 := by
    intro p hp
    simp only [restricted_T, prs_T, List.mem_map] at hp
    obtain ⟨⟨c, b⟩, hcb, rfl⟩ := hp
    have hb := M.prios_valid (c, b) hcb
    refine ⟨M.inter_valid _ _ htotal_v hb, ?_⟩
    rw [M.inter_denote _ _ htotal_v hb]
    exact Set.inter_subset_left
  have hprios_denote_T : ∀ p ∈ restricted_T.prios, B_T.denote p.2 = {v : T | G_T.prio v = p.1} := by
    intro p hp
    simp only [restricted_T, prs_T, List.mem_map] at hp
    obtain ⟨⟨c, b⟩, hcb, rfl⟩ := hp
    have hb := M.prios_valid (c, b) hcb
    have hbd := M.prios_denote (c, b) hcb
    ext x
    simp only [B_T, Set.mem_preimage, M.inter_denote _ _ htotal_v hb, Set.mem_inter_iff, hbd,
      Set.mem_ofPred_eq, G_T]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have hprios_cover_T : ∀ v : T, ∃ p ∈ restricted_T.prios, G_T.prio v = p.1 := by
    intro v
    obtain ⟨⟨c, b⟩, hcb, hprio⟩ := M.prios_cover v.1
    exact ⟨(c, O.inter total b), List.mem_map.mpr ⟨(c, b), hcb, rfl⟩, hprio⟩
  have hinter_ps : ∀ u q, B_T.Valid u → restricted.inter u (restricted.playerSet q) =
      restricted.inter u (ps_T q) := by
    intro u q hu
    dsimp only [restricted, restrictOps, ps_T]
    split_ifs
    · rfl
    · rw [M.ext _ _ (M.inter_valid _ _ hu.1 M.allVertices_valid) (M.inter_valid _ _ hu.1 htotal_v),
        M.inter_denote _ _ hu.1 M.allVertices_valid, M.inter_denote _ _ hu.1 htotal_v,
        M.allVertices_denote, Set.inter_univ, Set.inter_eq_left.mpr hu.2]
  have hmaxPrio_eq : ∀ X, B_T.Valid X → restricted.maxPrioBlock X = restricted_T.maxPrioBlock X := by
    intro X hX
    unfold SetOps.maxPrioBlock
    exact maxPrioBlock_map_eq O total X O.prios none fun p hp => by
      have hpv := M.prios_valid p hp
      rw [M.ext _ _ (M.inter_valid _ _ hX.1 hpv)
        (M.inter_valid _ _ hX.1 (M.inter_valid _ _ htotal_v hpv)),
        M.inter_denote _ _ hX.1 hpv,
        M.inter_denote _ _ hX.1 (M.inter_valid _ _ htotal_v hpv),
        M.inter_denote _ _ htotal_v hpv]
      ext v
      simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨hvX, hvb⟩ => ⟨hvX, hX.2 hvX, hvb⟩, fun ⟨hvX, _, hvb⟩ => ⟨hvX, hvb⟩⟩
  have hsol_eq : zielonkaLayeredAux restricted verifyAlg total =
      zielonkaLayeredAux restricted_T verifyAlg total :=
    (zielonkaLayeredAux_override_eq G_T restricted ps_T prs_T B_T verifyAlg hverAlg_ne
      hinter_ps hmaxPrio_eq hprios_valid_T (restricted.card total) total rfl
      ⟨htotal_v, Set.Subset.rfl⟩).1
  have hsub_T : G_T.IsSubgame (B_T.denote total) := fun x _ => by
    obtain ⟨y, hy⟩ := G_T.total x
    exact ⟨y, y.2, hy⟩
  have hz_T := zielonkaLayeredAux_correct_base G_T restricted_T B_T verifyAlg total
    hcard_T hprios_valid_T hprios_denote_T hprios_cover_T
    (fun h => absurd h hverAlg_ne) ⟨htotal_v, Set.Subset.rfl⟩ hsub_T
  -- 5. Unpack `verifyStrategy = true` and prove `MovesWin`
  change (if (!O.isEmpty escapes) = true then false
    else O.isEmpty (O.diff W ((zielonkaLayeredAux restricted verifyAlg total).win α))) = true at hver
  have hesc_emp : O.isEmpty escapes = true := by
    by_contra h
    have hf : O.isEmpty escapes = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hver
  simp only [hesc_emp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
  rw [hsol_eq] at hver
  set sol := zielonkaLayeredAux restricted_T verifyAlg total
  obtain ⟨hsol_v, _, _, _, _, hsol_mw⟩ := hz_T
  have hW_closed : ∀ x ∈ M.denote W, ∀ y, edgeRes G O M α pieces x y → y ∈ M.denote W := by
    obtain ⟨hesc_v, hesc_d⟩ := succRestricted_spec G O M α pieces W (O.diff O.allVertices W)
      hpieces hW (M.diff_valid _ _ M.allVertices_valid hW)
    have hesc_e : M.denote escapes = ∅ := (M.toBase.isEmpty_iff hesc_v).mp hesc_emp
    intro x hxW y hedge
    by_contra hyW
    have hy_mem : y ∈ M.denote escapes := by
      rw [hesc_d]
      refine ⟨?_, x, hxW, hedge⟩
      rw [M.diff_denote _ _ M.allVertices_valid hW, M.allVertices_denote]
      exact ⟨Set.mem_univ y, hyW⟩
    rw [hesc_e] at hy_mem
    exact hy_mem
  have hW_sub_win : M.denote W ⊆ M.denote (sol.win α) := by
    have hdiff_v : M.Valid (O.diff W (sol.win α)) := M.diff_valid _ _ hW (hsol_v α).1
    have hdiff_e : M.denote (O.diff W (sol.win α)) = ∅ := (M.toBase.isEmpty_iff hdiff_v).mp hver
    rw [M.diff_denote _ _ hW (hsol_v α).1, Set.sdiff_eq_empty] at hdiff_e
    exact hdiff_e
  have hW_sub_total : M.denote W ⊆ M.denote total := Set.Subset.trans hW_sub_win (hsol_v α).2
  constructor
  · intro v hvW ho
    have hv_ndead : v ∉ M.denote dead := by
      have hvt := hW_sub_total hvW
      rw [htotal_d] at hvt
      exact hvt.2
    have hv_nsinks : v ∉ M.denote sinksα := fun h => hv_ndead (hsinks_dead h)
    obtain ⟨w, hedge, hlm⟩ := exists_edgeRes_of_not_mem_sinksα G O M α pieces hpieces v hv_nsinks
    exact ⟨w, Set.mem_univ w, hedge, hlm ho⟩
  · intro σ hσ v hvW
    have hstep_res : ∀ u u', u ∈ M.denote W → G.Step Set.univ α σ u u' →
        edgeRes G O M α pieces u u' ∧ u' ∈ M.denote W := by
      intro u u' huW ⟨_, _, hedge, hown⟩
      have hres : edgeRes G O M α pieces u u' :=
        ⟨hedge, fun ho => hown ho ▸ hσ u huW ho⟩
      exact ⟨hres, hW_closed u huW u' hres⟩
    constructor
    · intro w hreach
      have hwW : w ∈ M.denote W := by
        induction hreach with
        | refl => exact hvW
        | tail _ hstep ih => exact (hstep_res _ _ ih hstep).2
      by_cases ho : G.owner w = α
      · have hlm := hσ w hwW ho
        have hedge : G.edge w (σ w) := ((layeredMoves_map_iff G O M α pieces w (σ w)).1 hlm).2.1
        exact ⟨σ w, Set.mem_univ w, Set.mem_univ (σ w), hedge, fun _ => rfl⟩
      · obtain ⟨u, hedge⟩ := G.total w
        exact ⟨u, Set.mem_univ w, Set.mem_univ u, hedge, fun h => absurd h ho⟩
    · intro p hp0 hp
      have hpW : ∀ n, p n ∈ M.denote W := by
        intro n
        induction n with
        | zero => exact hp0 ▸ hvW
        | succ n ih => exact (hstep_res (p n) (p (n + 1)) ih (hp n)).2
      let p_T : Cslib.ωSequence T := ⟨fun n => ⟨p n, hW_sub_total (hpW n)⟩⟩
      have hp_T_conf : G_T.ConformingPlay (B_T.denote total) α id p_T := fun n => by
        refine ⟨(p_T n).2, (p_T (n + 1)).2, (hstep_res (p n) (p (n + 1)) (hpW n) (hp n)).1, ?_⟩
        intro ho
        exact absurd ho (player_opp_ne α)
      have hv_T_win : p_T 0 ∈ B_T.denote (sol.win α) := hW_sub_win (hpW 0)
      have hwin_T : G_T.WinsFrom (B_T.denote total) α id (p_T 0) :=
        (hsol_mw α).2 id (fun _ _ ho => absurd ho (player_opp_ne α)) (p_T 0) hv_T_win
      have hplay_T : G_T.PlayWonBy α p_T := hwin_T.2 p_T rfl hp_T_conf
      have hmap_eq : p_T.map G_T.prio = p.map G.prio := rfl
      unfold Game.PlayWonBy Game.MaxInfPrio at hplay_T ⊢
      rwa [hmap_eq] at hplay_T

end MercLib.ParityGame
