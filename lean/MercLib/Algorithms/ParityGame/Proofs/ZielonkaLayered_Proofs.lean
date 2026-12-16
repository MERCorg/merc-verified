module

public import MercLib.Algorithms.ParityGame.ZielonkaLayered
import all MercLib.Algorithms.ParityGame.Proofs.SymbolicAttractor_Proofs
import all MercLib.Theory.ParityGame.Proofs.Layered_Proofs
import all MercLib.Theory.ParityGame.Proofs.Attractor_Proofs
import all MercLib.Theory.ParityGame.Proofs.Game_Proofs

open Cslib (ωSequence)

@[expose] public section

/-!
# Proofs: symbolic Zielonka's algorithm with layered strategies

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorem is
stated in `Challenges/ParityGame.lean` (human-vetted).
-/

namespace MercLib.ParityGame

variable {V S : Type*}

/-! ### Generic helpers for attractors, `maxPrioBlock`, and layered moves -/

private theorem runAttractor_correct_base {G : Game V} {O : SetOps S} (B : BaseSetModel V G O)
    (alg : AttractorAlg)
    (hSat : alg = .saturation → ∀ (X' U' : S) (α : Player),
      B.Valid X' → B.Valid U' → G.IsSubgame (B.denote X') → B.denote U' ⊆ B.denote X' →
      let res := attrSaturation O X' α U' O.empty
      B.Valid res.1 ∧ (∀ L ∈ res.2, B.Valid L) ∧
        B.denote res.1 = G.attr (B.denote X') α (B.denote U') ∧
        G.AttrLayers (B.denote X') α (B.denote U') (res.2.map B.denote))
    (X : S) (α : Player) (U : S)
    (hX : B.Valid X) (hU : B.Valid U) (hsub : G.IsSubgame (B.denote X))
    (hUX : B.denote U ⊆ B.denote X) :
    let res := runAttractor O alg X α U O.empty
    B.Valid res.1 ∧ (∀ L ∈ res.2, B.Valid L) ∧
      B.denote res.1 = G.attr (B.denote X) α (B.denote U) ∧
      G.AttrLayers (B.denote X) α (B.denote U) (res.2.map B.denote) := by
  cases alg with
  | frontier => exact attrFrontier_correct_base B X α U hX hU hsub hUX
  | chaining => exact attrChaining_correct_base B X α U hX hU hsub hUX
  | saturation => exact hSat rfl X U α hX hU hsub hUX

private def maxPrioStep (O : SetOps S) (X : S) (best : Option (ℕ × S)) : ℕ × S → Option (ℕ × S)
  | (c, block) =>
    let U := O.inter X block
    if O.isEmpty U then best
    else match best with
      | none => some (c, U)
      | some (d, _) => if d < c then some (c, U) else best

private def MaxPrioBestInv {G : Game V} {O : SetOps S} (B : BaseSetModel V G O) (X : S) :
    Option (ℕ × S) → Prop
  | none => True
  | some (d, U) =>
      B.Valid U ∧ B.denote U = {v ∈ B.denote X | G.prio v = d} ∧ (B.denote U).Nonempty

private theorem maxPrioBlock_foldl_spec {G : Game V} {O : SetOps S} (B : BaseSetModel V G O)
    {X : S} (hX : B.Valid X) :
    ∀ (ps : List (ℕ × S))
      (_hps_v : ∀ p ∈ ps, B.Valid p.2)
      (_hps_d : ∀ p ∈ ps, B.denote p.2 = {v | G.prio v = p.1})
      (best : Option (ℕ × S)) (_hbest : MaxPrioBestInv B X best),
      let res := ps.foldl (maxPrioStep O X) best
      MaxPrioBestInv B X res ∧
      (∀ d₀ U₀, best = some (d₀, U₀) → ∃ d U, res = some (d, U) ∧ d₀ ≤ d) ∧
      (∀ p ∈ ps, (∃ v ∈ B.denote X, G.prio v = p.1) → ∃ d U, res = some (d, U) ∧ p.1 ≤ d)
  | [], _, _, best, hbest => by
      refine ⟨hbest, ?_, fun _ hp => nomatch hp⟩
      rintro d₀ U₀ rfl
      exact ⟨d₀, U₀, rfl, le_rfl⟩
  | (c, block) :: rest, hps_v, hps_d, best, hbest => by
      have hb_v : B.Valid block := hps_v (c, block) List.mem_cons_self
      have hb_d : B.denote block = {v | G.prio v = c} := hps_d (c, block) List.mem_cons_self
      have hU_v : B.Valid (O.inter X block) := B.inter_valid X block hX hb_v
      have hU_d : B.denote (O.inter X block) = {v ∈ B.denote X | G.prio v = c} := by
        rw [B.inter_denote X block hX hb_v, hb_d]
        rfl
      set best' := maxPrioStep O X best (c, block)
      have hbest' : MaxPrioBestInv B X best' := by
        dsimp only [best', maxPrioStep]
        by_cases he : O.isEmpty (O.inter X block) = true
        · simp only [he, ↓reduceIte]
          exact hbest
        · have hne : (B.denote (O.inter X block)).Nonempty :=
            (B.isEmpty_false_iff hU_v).mp (Bool.eq_false_iff.mpr he)
          simp only [he, Bool.false_eq_true, ↓reduceIte]
          cases best with
          | none => exact ⟨hU_v, hU_d, hne⟩
          | some p =>
            by_cases hlt : p.1 < c
            · simp only [hlt, ↓reduceIte]
              exact ⟨hU_v, hU_d, hne⟩
            · simp only [hlt, ↓reduceIte]
              exact hbest
      have hmono : ∀ d₀ U₀, best = some (d₀, U₀) → ∃ d₁ U₁, best' = some (d₁, U₁) ∧ d₀ ≤ d₁ := by
        rintro d₀ U₀ rfl
        dsimp only [best', maxPrioStep]
        by_cases he : O.isEmpty (O.inter X block) = true
        · simp only [he, ↓reduceIte]
          exact ⟨d₀, U₀, rfl, le_rfl⟩
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : d₀ < c
          · simp only [hlt, ↓reduceIte]
            exact ⟨c, O.inter X block, rfl, Nat.le_of_lt hlt⟩
          · simp only [hlt, ↓reduceIte]
            exact ⟨d₀, U₀, rfl, le_rfl⟩
      have hhead : (∃ v ∈ B.denote X, G.prio v = c) → ∃ d₁ U₁, best' = some (d₁, U₁) ∧ c ≤ d₁ := by
        rintro ⟨v, hvX, hvp⟩
        have hne : (B.denote (O.inter X block)).Nonempty := ⟨v, by rw [hU_d]; exact ⟨hvX, hvp⟩⟩
        have hf : O.isEmpty (O.inter X block) = false := (B.isEmpty_false_iff hU_v).mpr hne
        dsimp only [best', maxPrioStep]
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        cases best with
        | none => exact ⟨c, O.inter X block, rfl, le_rfl⟩
        | some p =>
          by_cases hlt : p.1 < c
          · simp only [hlt, ↓reduceIte]
            exact ⟨c, O.inter X block, rfl, le_rfl⟩
          · simp only [hlt, ↓reduceIte]
            exact ⟨p.1, p.2, rfl, Nat.le_of_not_lt hlt⟩
      have hrest_v : ∀ p ∈ rest, B.Valid p.2 := fun p hp => hps_v p (List.mem_cons_of_mem _ hp)
      have hrest_d : ∀ p ∈ rest, B.denote p.2 = {v | G.prio v = p.1} :=
        fun p hp => hps_d p (List.mem_cons_of_mem _ hp)
      obtain ⟨h1, h2, h3⟩ := maxPrioBlock_foldl_spec B hX rest hrest_v hrest_d best' hbest'
      dsimp only
      rw [List.foldl_cons]
      refine ⟨h1, ?_, ?_⟩
      · intro d₀ U₀ hbe
        obtain ⟨d₁, U₁, hb', hle₁⟩ := hmono d₀ U₀ hbe
        obtain ⟨d, U, hres, hle₂⟩ := h2 d₁ U₁ hb'
        exact ⟨d, U, hres, Nat.le_trans hle₁ hle₂⟩
      · intro p hp hex
        rcases List.mem_cons.mp hp with rfl | hp'
        · obtain ⟨d₁, U₁, hb', hle₁⟩ := hhead hex
          obtain ⟨d, U, hres, hle₂⟩ := h2 d₁ U₁ hb'
          exact ⟨d, U, hres, Nat.le_trans hle₁ hle₂⟩
        · exact h3 p hp' hex

private theorem maxPrioBlock_spec {G : Game V} {O : SetOps S} (B : BaseSetModel V G O)
    (hprios_valid : ∀ p ∈ O.prios, B.Valid p.2)
    (hprios_denote : ∀ p ∈ O.prios, B.denote p.2 = {v | G.prio v = p.1})
    (hprios_cover : ∀ v : V, ∃ p ∈ O.prios, G.prio v = p.1)
    {X : S} (hX : B.Valid X) (hne : (B.denote X).Nonempty) :
    ∃ d U, O.maxPrioBlock X = some (d, U) ∧
      B.Valid U ∧
      B.denote U = {v ∈ B.denote X | G.prio v = d} ∧
      (B.denote U).Nonempty ∧
      ∀ v ∈ B.denote X, G.prio v ≤ d := by
  obtain ⟨hinv, -, hcov⟩ :=
    maxPrioBlock_foldl_spec B hX O.prios hprios_valid hprios_denote none trivial
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := hprios_cover v₀
  obtain ⟨d, U, hres, -⟩ := hcov p₀ hp₀_mem ⟨v₀, hv₀, hp₀_eq⟩
  have hres' : O.maxPrioBlock X = some (d, U) := hres
  rw [hres] at hinv
  obtain ⟨hU_v, hU_d, hU_ne⟩ := hinv
  refine ⟨d, U, hres', hU_v, hU_d, hU_ne, fun v hvX => ?_⟩
  obtain ⟨p, hp_mem, hp_eq⟩ := hprios_cover v
  obtain ⟨d', U', hres₂, hle⟩ := hcov p hp_mem ⟨v, hvX, hp_eq⟩
  have hd : d' = d := by
    have h := hres₂.symm.trans hres
    exact (Prod.mk.inj (Option.some.inj h)).1
  omega

private theorem pushPiece_forall {P : S → Prop} {pieces : List (List S)} {layers : List S}
    (hp : ∀ piece ∈ pieces, ∀ L ∈ piece, P L) (hl : ∀ L ∈ layers, P L) :
    ∀ piece ∈ pushPiece pieces layers, ∀ L ∈ piece, P L := by
  unfold pushPiece
  split_ifs
  · intro piece hpiece
    rcases List.mem_append.mp hpiece with h | h
    · exact hp piece h
    · simp only [List.mem_singleton] at h
      exact h ▸ hl
  · exact hp

private theorem layeredMoves_pushPiece_iff {G : Game V} {X : Set V} {α : Player}
    {f : S → Set V} {pieces : List (List S)} {layers : List S} {v w : V} :
    G.LayeredMoves X α ((pushPiece pieces layers).map (·.map f)) v w ↔
      G.LayeredMoves X α (pieces.map (·.map f)) v w ∨ G.PieceMoves X α (layers.map f) v w := by
  unfold pushPiece
  split_ifs with hlen
  · simp only [List.map_append, List.map_singleton, Game.LayeredMoves, List.mem_append,
      List.mem_singleton]
    grind
  · constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨_, _, _, _, i, j, hi, hj, _, _⟩)
      · exact h
      · simp only [List.length_map] at hi
        omega

private theorem layeredMoves_append_iff {G : Game V} {X : Set V} {α : Player}
    {ls₁ ls₂ : LayeredStrategy V} {v w : V} :
    G.LayeredMoves X α (ls₁ ++ ls₂) v w ↔
      G.LayeredMoves X α ls₁ v w ∨ G.LayeredMoves X α ls₂ v w := by
  simp only [Game.LayeredMoves, List.mem_append]
  grind

private theorem map_subset {f : S → Set V} {ls : List S} {W : Set V}
    (h : ∀ L ∈ ls, f L ⊆ W) : ∀ L ∈ ls.map f, L ⊆ W := by
  intro L hL
  obtain ⟨L', hLm, rfl⟩ := List.mem_map.mp hL
  exact h L' hLm

private theorem map_map_subset {f : S → Set V} {ps : List (List S)} {W : Set V}
    (h : ∀ piece ∈ ps, ∀ L ∈ piece, f L ⊆ W) :
    ∀ piece ∈ ps.map (·.map f), ∀ L ∈ piece, L ⊆ W := by
  intro p hp
  obtain ⟨piece, hpm, rfl⟩ := List.mem_map.mp hp
  exact map_subset (h piece hpm)

private theorem pieceMoves_endpoints {G : Game V} {X : Set V} {α : Player}
    {piece : List (Set V)} {W : Set V} (hsub : ∀ L ∈ piece, L ⊆ W)
    {v w : V} (hm : G.PieceMoves X α piece v w) : v ∈ W ∧ w ∈ W := by
  obtain ⟨_, _, _, _, i, j, hi, hj, hvi, hwj⟩ := hm
  exact ⟨hsub _ (List.getElem_mem hi) hvi, hsub _ (List.getElem_mem (Nat.lt_trans hj hi)) hwj⟩

private theorem layeredMoves_endpoints {G : Game V} {X : Set V} {α : Player}
    {ls : LayeredStrategy V} {W : Set V} (hsub : ∀ piece ∈ ls, ∀ L ∈ piece, L ⊆ W)
    {v w : V} (hm : G.LayeredMoves X α ls v w) : v ∈ W ∧ w ∈ W := by
  obtain ⟨piece, hp, hpm⟩ := hm
  exact pieceMoves_endpoints (hsub piece hp) hpm

private theorem layeredMoves_subgame_iff {G : Game V} {Y X : Set V} {α : Player}
    {ls : LayeredStrategy V} (hYX : Y ⊆ X)
    (hsub : ∀ piece ∈ ls, ∀ L ∈ piece, L ⊆ Y) {v w : V} :
    G.LayeredMoves X α ls v w ↔ G.LayeredMoves Y α ls v w := by
  constructor
  · rintro ⟨piece, hp, _, _, ho, he, i, j, hi, hj, hvi, hwj⟩
    have hvY : v ∈ Y := hsub piece hp _ (List.getElem_mem hi) hvi
    have hwY : w ∈ Y := hsub piece hp _ (List.getElem_mem (Nat.lt_trans hj hi)) hwj
    exact ⟨piece, hp, hvY, hwY, ho, he, i, j, hi, hj, hvi, hwj⟩
  · rintro ⟨piece, hp, hvY, hwY, ho, he, i, j, hi, hj, hvi, hwj⟩
    exact ⟨piece, hp, hYX hvY, hYX hwY, ho, he, i, j, hi, hj, hvi, hwj⟩

private theorem not_pieceMoves_of_not_mem_pos {G : Game V} {X : Set V} {α : Player}
    {piece : List (Set V)} {v w : V}
    (h : ∀ (i : ℕ) (hi : i < piece.length), 0 < i → v ∉ piece[i]) :
    ¬ G.PieceMoves X α piece v w := by
  rintro ⟨_, _, _, _, i, j, hi, hj, hvi, _⟩
  exact h i hi (by omega) hvi

private theorem attrLayers_all_subset {G : Game V} {X U : Set V} {α : Player}
    {ls : List (Set V)} (hU : U ⊆ X) (h : G.AttrLayers X α U ls) :
    ∀ L ∈ ls, L ⊆ G.attr X α U ∧ L ⊆ X := by
  obtain ⟨_, _, _, hunion, _⟩ := h
  have hAX : G.attr X α U ⊆ X := G.attr_subset X α U hU
  intro L hL
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
  have hsub : ls[i] ⊆ G.attr X α U := by
    intro v hv
    rw [← hunion]
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hv⟩
  exact ⟨hsub, Set.Subset.trans hsub hAX⟩

private theorem attrLayers_pos_subset {G : Game V} {X U : Set V} {α : Player}
    {ls : List (Set V)} (h : G.AttrLayers X α U ls) :
    ∀ (i : ℕ) (hi : i < ls.length), 0 < i → ls[i] ⊆ G.attr X α U \ U := by
  obtain ⟨hne, h0, hdisj, hunion, _⟩ := h
  intro i hi hpos v hvi
  refine ⟨?_, ?_⟩
  · rw [← hunion]
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hvi⟩
  · intro hvU
    have hd : Disjoint (ls[0]'(List.length_pos_of_ne_nil hne)) ls[i] :=
      List.pairwise_iff_getElem.mp hdisj 0 i (List.length_pos_of_ne_nil hne) hi hpos
    exact Set.disjoint_left.mp hd (h0.symm ▸ hvU) hvi

private theorem conformingPlay_drop {G : Game V} {X : Set V} {α : Player} {σ : Strategy V}
    {p : ωSequence V} (hp : G.ConformingPlay X α σ p) (N : ℕ) :
    G.ConformingPlay X α σ (p.drop N) := by
  intro n
  simpa only [ωSequence.get_drop, Nat.add_assoc] using hp (N + n)

private theorem reflTransGen_closed {G : Game V} {X W : Set V} {α : Player} {σ : Strategy V}
    (hclosed : ∀ x ∈ W, ∀ y, G.Step X α σ x y → y ∈ W) {v w : V}
    (hv : v ∈ W) (h : Relation.ReflTransGen (G.Step X α σ) v w) : w ∈ W := by
  induction h with
  | refl => exact hv
  | tail _ hstep ih => exact hclosed _ ih _ hstep

private theorem conformingPlay_closed {G : Game V} {X W : Set V} {α : Player} {σ : Strategy V}
    (hclosed : ∀ x ∈ W, ∀ y, G.Step X α σ x y → y ∈ W) {p : ωSequence V}
    (hp0 : p 0 ∈ W) (hp : G.ConformingPlay X α σ p) : ∀ n, p n ∈ W := by
  intro n
  induction n with
  | zero => exact hp0
  | succ n ih => exact hclosed _ ih _ (hp n)

private theorem movesWin_step_of_mem {G : Game V} {X W : Set V} {α : Player}
    {ls : LayeredStrategy V} {σ : Strategy V}
    (hsub : G.IsSubgame X) (hWX : W ⊆ X)
    (hσ : ∀ x ∈ W, G.owner x = α → G.LayeredMoves X α ls x (σ x))
    {w : V} (hw : w ∈ W) : ∃ u, G.Step X α σ w u := by
  by_cases ho : G.owner w = α
  · obtain ⟨_, _, hwX, hσX, _, he, _⟩ := hσ w hw ho
    exact ⟨σ w, hwX, hσX, he, fun _ => rfl⟩
  · obtain ⟨u, huX, he⟩ := hsub w (hWX hw)
    exact ⟨u, hWX hw, huX, he, fun h => absurd h ho⟩

/-! ### Induction invariant for `zielonkaLayeredAux` -/

/-- Full recursion invariant for `zielonkaLayeredAux` on a subgame `X`. -/
private structure ZielonkaInv {G : Game V} {O : SetOps S} (B : BaseSetModel V G O)
    (X : S) (sol : SymbolicSolution S) : Prop where
  win_valid : ∀ i, B.Valid (sol.win i)
  pieces_valid : ∀ i, ∀ piece ∈ sol.pieces i, ∀ L ∈ piece, B.Valid L
  pieces_sub : ∀ i, ∀ piece ∈ sol.pieces i, ∀ L ∈ piece, B.denote L ⊆ B.denote (sol.win i)
  cover : B.denote (sol.win .zero) ∪ B.denote (sol.win .one) = B.denote X
  disj : Disjoint (B.denote (sol.win .zero)) (B.denote (sol.win .one))
  movesWin : ∀ i, G.MovesWin (B.denote X) i
    (G.LayeredMoves (B.denote X) i ((sol.pieces i).map (·.map B.denote)))
    (B.denote (sol.win i))
  opp_closed : ∀ i, ∀ v ∈ B.denote (sol.win i), G.owner v ≠ i →
    ∀ w ∈ B.denote X, G.edge v w → w ∈ B.denote (sol.win i)

private theorem ZielonkaInv.cover_player {G : Game V} {O : SetOps S} {B : BaseSetModel V G O}
    {X : S} {sol : SymbolicSolution S} (h : ZielonkaInv B X sol) (α : Player) :
    B.denote (sol.win α) ∪ B.denote (sol.win α.opp) = B.denote X := by
  cases α
  · exact h.cover
  · simpa [Player.opp, Set.union_comm] using h.cover

private theorem ZielonkaInv.disj_player {G : Game V} {O : SetOps S} {B : BaseSetModel V G O}
    {X : S} {sol : SymbolicSolution S} (h : ZielonkaInv B X sol) (α : Player) :
    Disjoint (B.denote (sol.win α)) (B.denote (sol.win α.opp)) := by
  cases α
  · exact h.disj
  · exact h.disj.symm

private theorem ZielonkaInv.win_sub {G : Game V} {O : SetOps S} {B : BaseSetModel V G O}
    {X : S} {sol : SymbolicSolution S} (h : ZielonkaInv B X sol) (i : Player) :
    B.denote (sol.win i) ⊆ B.denote X := by
  rw [← h.cover_player i]
  exact Set.subset_union_left

private theorem ZielonkaInv.empty {G : Game V} {O : SetOps S} (B : BaseSetModel V G O)
    {X : S} (hXe : B.denote X = ∅) :
    ZielonkaInv B X (SymbolicSolution.empty O) where
  win_valid := fun _ => B.empty_valid
  pieces_valid := fun _ _ h => nomatch h
  pieces_sub := fun _ _ h => nomatch h
  cover := by simp [SymbolicSolution.empty, B.empty_denote, hXe]
  disj := by simp [SymbolicSolution.empty, B.empty_denote]
  movesWin := fun _ => by
    simp only [SymbolicSolution.empty, B.empty_denote]
    exact ⟨fun _ hv => False.elim hv, fun _ _ _ hv => False.elim hv⟩
  opp_closed := fun _ _ hv => by simp [SymbolicSolution.empty, B.empty_denote] at hv

private theorem player_opp_ne (α : Player) : α.opp ≠ α := by
  cases α <;> decide

private theorem player_ne_iff_eq_opp (p α : Player) : p ≠ α ↔ p = α.opp := by
  cases p <;> cases α <;> decide

private theorem player_opp_opp (α : Player) : α.opp.opp = α := by
  cases α <;> rfl

/-! ### `then` branch (`r₁.win α.opp = ∅`) -/

private theorem zielonkaLayeredAux_then_inv {G : Game V} {O : SetOps S} (B : BaseSetModel V G O)
    {X U A rem : S} {d : ℕ} {layersA : List S} {r₁ : SymbolicSolution S}
    (hX : B.Valid X) (hsub : G.IsSubgame (B.denote X))
    (hU : B.Valid U) (hU_d : B.denote U = {v ∈ B.denote X | G.prio v = d})
    (hmax : ∀ v ∈ B.denote X, G.prio v ≤ d)
    (hA_d : B.denote A = G.attr (B.denote X) (Player.ofPrio d) (B.denote U))
    (hlA_v : ∀ L ∈ layersA, B.Valid L)
    (hlA : G.AttrLayers (B.denote X) (Player.ofPrio d) (B.denote U) (layersA.map B.denote))
    (hrem_d : B.denote rem = B.denote X \ B.denote A)
    (hr₁ : ZielonkaInv B rem r₁)
    (hemp : B.denote (r₁.win (Player.ofPrio d).opp) = ∅) :
    let α := Player.ofPrio d
    let pα := pushPiece (pushPiece (r₁.pieces α) layersA) [X, O.inter U (O.playerSet α)]
    ZielonkaInv B X
      { win := fun p => if p = α then X else O.empty
        pieces := fun p => if p = α then pα else [] } := by
  set α := Player.ofPrio d
  set Uα := O.inter U (O.playerSet α)
  set pα := pushPiece (pushPiece (r₁.pieces α) layersA) [X, Uα]
  have hUX : B.denote U ⊆ B.denote X := by rw [hU_d]; exact fun v hv => hv.1
  have hUm : ∀ v ∈ B.denote U, G.prio v = d := by rw [hU_d]; exact fun v hv => hv.2
  have hUα_v : B.Valid Uα := B.inter_valid U _ hU (B.playerSet_valid α)
  have hUα_d : B.denote Uα = B.denote U ∩ {v | G.owner v = α} := by
    rw [B.inter_denote U _ hU (B.playerSet_valid α), B.playerSet_denote α]
  have hAX : B.denote A ⊆ B.denote X := hA_d ▸ G.attr_subset (B.denote X) α (B.denote U) hUX
  have hUA : B.denote U ⊆ B.denote A := hA_d ▸ G.subset_attr (B.denote X) α (B.denote U)
  have hr₁_win : B.denote (r₁.win α) = B.denote rem := by
    have hcov := hr₁.cover_player α
    rw [hemp, Set.union_empty] at hcov
    exact hcov
  have hremX : B.denote rem ⊆ B.denote X := by rw [hrem_d]; exact Set.sdiff_subset
  have hlA_sub : ∀ L ∈ layersA, B.denote L ⊆ B.denote X := fun L hL =>
    (attrLayers_all_subset hUX hlA (B.denote L) (List.mem_map_of_mem hL)).2
  have hr₁_p_sub : ∀ piece ∈ r₁.pieces α, ∀ L ∈ piece, B.denote L ⊆ B.denote rem := by
    intro piece hp L hL
    rw [← hr₁_win]
    exact hr₁.pieces_sub α piece hp L hL
  have hM_iff : ∀ v w,
      G.LayeredMoves (B.denote X) α (pα.map (·.map B.denote)) v w ↔
        G.LayeredMoves (B.denote rem) α ((r₁.pieces α).map (·.map B.denote)) v w ∨
        G.PieceMoves (B.denote X) α (layersA.map B.denote) v w ∨
        G.PieceMoves (B.denote X) α [B.denote X, B.denote Uα] v w := by
    intro v w
    rw [layeredMoves_pushPiece_iff, layeredMoves_pushPiece_iff]
    rw [layeredMoves_subgame_iff hremX (map_map_subset hr₁_p_sub)]
    simp only [List.map_cons, List.map_nil]
    tauto
  have hUα_not : ∀ v w, v ∉ B.denote U →
      ¬ G.PieceMoves (B.denote X) α [B.denote X, B.denote Uα] v w := by
    intro v w hvU
    refine not_pieceMoves_of_not_mem_pos fun i hi hpos hvi => ?_
    have hi1 : i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hvi
    rw [hUα_d] at hvi
    exact hvU hvi.1
  have hlA_not : ∀ v w, v ∉ B.denote A \ B.denote U →
      ¬ G.PieceMoves (B.denote X) α (layersA.map B.denote) v w := by
    intro v w hv
    refine not_pieceMoves_of_not_mem_pos fun i hi hpos hvi => ?_
    have hmem := attrLayers_pos_subset hlA i hi hpos hvi
    rw [← hA_d] at hmem
    exact hv hmem
  have hr₁_not : ∀ v w, v ∉ B.denote rem →
      ¬ G.LayeredMoves (B.denote rem) α ((r₁.pieces α).map (·.map B.denote)) v w := by
    intro v w hv hm
    exact hv (layeredMoves_endpoints (map_map_subset hr₁_p_sub) hm).1
  refine
    { win_valid := fun i => by dsimp only; split_ifs; exact hX; exact B.empty_valid
      pieces_valid := fun i => by
        dsimp only
        split_ifs
        · refine pushPiece_forall (pushPiece_forall (hr₁.pieces_valid α) hlA_v) ?_
          intro L hL
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl
          · exact hX
          · exact hUα_v
        · intro _ h; exact nomatch h
      pieces_sub := fun i => by
        dsimp only
        split_ifs
        · refine pushPiece_forall (pushPiece_forall
            (fun piece hp L hL => Set.Subset.trans (hr₁_p_sub piece hp L hL) hremX) hlA_sub) ?_
          intro L hL
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl
          · exact subset_rfl
          · rw [hUα_d]; exact Set.Subset.trans Set.inter_subset_left hUX
        · intro _ h; exact nomatch h
      cover := by
        cases hα : α <;> simp [B.empty_denote]
      disj := by
        cases hα : α <;> simp [B.empty_denote]
      opp_closed := fun i => by
        dsimp only
        split_ifs
        · intro _ _ _ w hw _; exact hw
        · intro _ hv; rw [B.empty_denote] at hv; exact nomatch hv
      movesWin := fun i => ?_ }
  by_cases hi : i = α
  · subst hi
    simp only [↓reduceIte]
    have hforces := G.layeredAttractorForces (B.denote X) α (B.denote U) (layersA.map B.denote)
      hsub hUX hlA
    refine ⟨?_, ?_⟩
    · intro v hvX ho
      by_cases hvU : v ∈ B.denote U
      · obtain ⟨w, hwX, he⟩ := hsub v hvX
        refine ⟨w, hwX, he, (hM_iff v w).2 (Or.inr (Or.inr ?_))⟩
        refine ⟨hvX, hwX, ho, he, 1, 0, by simp, by omega, ?_, ?_⟩
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, hUα_d]
          exact ⟨hvU, ho⟩
        · simp only [List.getElem_cons_zero]
          exact hwX
      · by_cases hvA : v ∈ B.denote A
        · obtain ⟨w, hpm⟩ := hforces.1 v (hA_d ▸ hvA) hvU ho
          exact ⟨w, hpm.2.1, hpm.2.2.2.1, (hM_iff v w).2 (Or.inr (Or.inl hpm))⟩
        · have hv_rem : v ∈ B.denote (r₁.win α) := by
            rw [hr₁_win, hrem_d]; exact ⟨hvX, hvA⟩
          obtain ⟨w, hw_rem, he, hlm⟩ := (hr₁.movesWin α).1 v hv_rem ho
          exact ⟨w, hremX hw_rem, he, (hM_iff v w).2 (Or.inl hlm)⟩
    · intro σ hσ v hvX
      have hσ_A : ∀ x ∈ G.attr (B.denote X) α (B.denote U), x ∉ B.denote U → G.owner x = α →
          G.PieceMoves (B.denote X) α (layersA.map B.denote) x (σ x) := by
        intro x hxA hxU ho
        have hxA' : x ∈ B.denote A := hA_d.symm ▸ hxA
        have hm := (hM_iff x (σ x)).1 (hσ x (hAX hxA') ho)
        rcases hm with h1 | h2 | h3
        · exact absurd h1 (hr₁_not x (σ x) (by rw [hrem_d]; exact fun h => h.2 hxA'))
        · exact h2
        · exact absurd h3 (hUα_not x (σ x) hxU)
      have hσ_rem : ∀ x ∈ B.denote (r₁.win α), G.owner x = α →
          G.LayeredMoves (B.denote rem) α ((r₁.pieces α).map (·.map B.denote)) x (σ x) := by
        intro x hx ho
        rw [hr₁_win] at hx
        have hxA : x ∉ B.denote A := by rw [hrem_d] at hx; exact hx.2
        have hxU : x ∉ B.denote U := fun h => hxA (hUA h)
        have hm := (hM_iff x (σ x)).1 (hσ x (hremX hx) ho)
        rcases hm with h1 | h2 | h3
        · exact h1
        · exact absurd h2 (hlA_not x (σ x) (fun h => hxA h.1))
        · exact absurd h3 (hUα_not x (σ x) hxU)
      refine ⟨?_, ?_⟩
      · intro w hw
        have hwX : w ∈ B.denote X :=
          reflTransGen_closed (fun _ _ _ hs => hs.2.1) hvX hw
        exact movesWin_step_of_mem hsub subset_rfl hσ hwX
      · intro p _ hp
        by_cases hinf : ∃ᶠ n in Filter.atTop, p n ∈ B.denote U
        · refine ⟨d, ⟨?_, ?_⟩, rfl⟩
          · show ∃ᶠ n in Filter.atTop, (p.map G.prio) n = d
            exact hinf.mono fun n hn => by simp [ωSequence.map, hUm _ hn]
          · intro m hm
            obtain ⟨n, hn⟩ := (show ∃ᶠ n in Filter.atTop, (p.map G.prio) n = m from hm).exists
            have hpn : G.prio (p n) = m := hn
            rw [← hpn]
            exact hmax _ (hp n).1
        · rw [Filter.not_frequently, Filter.eventually_atTop] at hinf
          obtain ⟨N, hN⟩ := hinf
          have hnoA : ∀ n ≥ N, p n ∉ B.denote A := by
            intro k hk hpA
            have hq : G.ConformingPlay (B.denote X) α σ (p.drop k) := conformingPlay_drop hp k
            have hq0 : (p.drop k) 0 ∈ G.attr (B.denote X) α (B.denote U) := by
              simpa [ωSequence.get_drop, hA_d] using hpA
            obtain ⟨m, hm⟩ := hforces.2 σ hσ_A (p.drop k) hq hq0
            simp only [ωSequence.get_drop] at hm
            exact hN (k + m) (by omega) hm
          have hq_rem : G.ConformingPlay (B.denote rem) α σ (p.drop N) := by
            intro n
            have h1 : p (N + n) ∈ B.denote rem := by
              rw [hrem_d]; exact ⟨(hp (N + n)).1, hnoA (N + n) (by omega)⟩
            have h2 : p (N + (n + 1)) ∈ B.denote rem := by
              rw [hrem_d]; exact ⟨(hp (N + (n + 1))).1, hnoA (N + (n + 1)) (by omega)⟩
            simpa only [ωSequence.get_drop, Nat.add_assoc] using
              show G.Step (B.denote rem) α σ (p (N + n)) (p (N + n + 1)) from
                ⟨h1, h2, (hp (N + n)).2.2.1, (hp (N + n)).2.2.2⟩
          have hq0 : (p.drop N) 0 ∈ B.denote (r₁.win α) := by
            rw [hr₁_win, hrem_d, ωSequence.get_drop]
            exact ⟨(hp (N + 0)).1, hnoA (N + 0) (by omega)⟩
          have hwin := ((hr₁.movesWin α).2 σ hσ_rem ((p.drop N) 0) hq0).2 (p.drop N) rfl hq_rem
          exact (G.playWonBy_drop α p N).mp hwin
  · simp only [hi, ↓reduceIte, B.empty_denote]
    exact ⟨fun _ hv => False.elim hv, fun _ _ _ hv => False.elim hv⟩

/-! ### `else` branch (`r₁.win α.opp ≠ ∅`) -/

private theorem zielonkaLayeredAux_else_inv {G : Game V} [Finite V] {O : SetOps S}
    (B : BaseSetModel V G O)
    {X U A rem AttrB rem₂ : S} {α : Player} {layersB : List S} {r₁ r₂ : SymbolicSolution S}
    (hsub : G.IsSubgame (B.denote X))
    (hUX : B.denote U ⊆ B.denote X)
    (hA_d : B.denote A = G.attr (B.denote X) α (B.denote U))
    (hrem_d : B.denote rem = B.denote X \ B.denote A)
    (hr₁ : ZielonkaInv B rem r₁)
    (hB_v : B.Valid AttrB)
    (hB_d : B.denote AttrB = G.attr (B.denote X) α.opp (B.denote (r₁.win α.opp)))
    (hlB_v : ∀ L ∈ layersB, B.Valid L)
    (hlB : G.AttrLayers (B.denote X) α.opp (B.denote (r₁.win α.opp)) (layersB.map B.denote))
    (hrem₂_d : B.denote rem₂ = B.denote X \ B.denote AttrB)
    (hr₂ : ZielonkaInv B rem₂ r₂) :
    let pOpp := pushPiece (r₁.pieces α.opp ++ r₂.pieces α.opp) layersB
    ZielonkaInv B X
      { win := fun p => if p = α then r₂.win α else O.union (r₂.win α.opp) AttrB
        pieces := fun p => if p = α then r₂.pieces α else pOpp } := by
  set W₁ := B.denote (r₁.win α.opp)
  set W₂α := B.denote (r₂.win α)
  set W₂o := B.denote (r₂.win α.opp)
  set pOpp := pushPiece (r₁.pieces α.opp ++ r₂.pieces α.opp) layersB
  have hremX : B.denote rem ⊆ B.denote X := by rw [hrem_d]; exact Set.sdiff_subset
  have hrem₂X : B.denote rem₂ ⊆ B.denote X := by rw [hrem₂_d]; exact Set.sdiff_subset
  have hW₁rem : W₁ ⊆ B.denote rem := hr₁.win_sub α.opp
  have hW₁X : W₁ ⊆ B.denote X := Set.Subset.trans hW₁rem hremX
  have hW₁B : W₁ ⊆ B.denote AttrB := hB_d ▸ G.subset_attr (B.denote X) α.opp W₁
  have hBX : B.denote AttrB ⊆ B.denote X := hB_d ▸ G.attr_subset (B.denote X) α.opp W₁ hW₁X
  have hW₂α_rem₂ : W₂α ⊆ B.denote rem₂ := hr₂.win_sub α
  have hW₂o_rem₂ : W₂o ⊆ B.denote rem₂ := hr₂.win_sub α.opp
  have hW₂αX : W₂α ⊆ B.denote X := Set.Subset.trans hW₂α_rem₂ hrem₂X
  have hW₂oX : W₂o ⊆ B.denote X := Set.Subset.trans hW₂o_rem₂ hrem₂X
  have hAtrap : ∀ v ∈ B.denote rem, G.owner v = α → ∀ w ∈ B.denote X, G.edge v w →
      w ∈ B.denote rem := by
    have ht := (G.attractorCorrect (B.denote X) α (B.denote U) hsub hUX).2.2.1
    intro v hv ho w hw he
    rw [hrem_d, hA_d] at hv ⊢
    exact ⟨hw, ht v hv ho w hw he⟩
  have hBtrap : ∀ v ∈ B.denote rem₂, G.owner v = α.opp → ∀ w ∈ B.denote X, G.edge v w →
      w ∈ B.denote rem₂ := by
    have ht := (G.attractorCorrect (B.denote X) α.opp W₁ hsub hW₁X).2.2.1
    intro v hv ho w hw he
    rw [hrem₂_d, hB_d] at hv ⊢
    exact ⟨hw, ht v hv ho w hw he⟩
  have hunion_v : B.Valid (O.union (r₂.win α.opp) AttrB) :=
    B.union_valid _ _ (hr₂.win_valid α.opp) hB_v
  have hunion_d : B.denote (O.union (r₂.win α.opp) AttrB) = W₂o ∪ B.denote AttrB :=
    B.union_denote _ _ (hr₂.win_valid α.opp) hB_v
  have hWoppX : W₂o ∪ B.denote AttrB ⊆ B.denote X := Set.union_subset hW₂oX hBX
  have hcover_α : W₂α ∪ (W₂o ∪ B.denote AttrB) = B.denote X := by
    rw [← Set.union_assoc, hr₂.cover_player α, hrem₂_d, Set.sdiff_union_of_subset hBX]
  have hdisj_α : Disjoint W₂α (W₂o ∪ B.denote AttrB) := by
    refine Set.disjoint_union_right.mpr ⟨hr₂.disj_player α, ?_⟩
    rw [Set.disjoint_left]
    intro v hv hvB
    have hv' := hW₂α_rem₂ hv
    rw [hrem₂_d] at hv'
    exact hv'.2 hvB
  have hopp_α : ∀ v ∈ W₂α, G.owner v ≠ α → ∀ w ∈ B.denote X, G.edge v w → w ∈ W₂α := by
    intro v hv ho w hw he
    have hvo : G.owner v = α.opp := (player_ne_iff_eq_opp _ _).mp ho
    have hw_rem₂ : w ∈ B.denote rem₂ := hBtrap v (hW₂α_rem₂ hv) hvo w hw he
    exact hr₂.opp_closed α v hv ho w hw_rem₂ he
  have hW₁_opp : ∀ v ∈ W₁, G.owner v ≠ α.opp → ∀ w ∈ B.denote X, G.edge v w → w ∈ W₁ := by
    intro v hv ho w hw he
    have hvo : G.owner v = α := by
      have := (player_ne_iff_eq_opp _ _).mp ho
      rwa [player_opp_opp] at this
    have hw_rem : w ∈ B.denote rem := hAtrap v (hW₁rem hv) hvo w hw he
    exact hr₁.opp_closed α.opp v hv ho w hw_rem he
  have hopp_opp : ∀ v ∈ W₂o ∪ B.denote AttrB, G.owner v ≠ α.opp →
      ∀ w ∈ B.denote X, G.edge v w → w ∈ W₂o ∪ B.denote AttrB := by
    intro v hv ho w hw he
    by_cases hvB : v ∈ B.denote AttrB
    · right
      by_cases hvW₁ : v ∈ W₁
      · exact hW₁B (hW₁_opp v hvW₁ ho w hw he)
      · rw [hB_d] at hvB ⊢
        exact G.attr_opp_closed (B.denote X) α.opp W₁ hvB hvW₁ ho w hw he
    · have hv2 : v ∈ W₂o := hv.resolve_right hvB
      by_cases hwB : w ∈ B.denote AttrB
      · exact Or.inr hwB
      · left
        have hw_rem₂ : w ∈ B.denote rem₂ := by rw [hrem₂_d]; exact ⟨hw, hwB⟩
        exact hr₂.opp_closed α.opp v hv2 ho w hw_rem₂ he
  have hr₁_p_sub : ∀ piece ∈ r₁.pieces α.opp, ∀ L ∈ piece, B.denote L ⊆ W₁ :=
    hr₁.pieces_sub α.opp
  have hr₂α_p_sub : ∀ piece ∈ r₂.pieces α, ∀ L ∈ piece, B.denote L ⊆ W₂α :=
    hr₂.pieces_sub α
  have hr₂o_p_sub : ∀ piece ∈ r₂.pieces α.opp, ∀ L ∈ piece, B.denote L ⊆ W₂o :=
    hr₂.pieces_sub α.opp
  have hlB_sub : ∀ L ∈ layersB, B.denote L ⊆ B.denote AttrB := fun L hL => by
    rw [hB_d]
    exact (attrLayers_all_subset hW₁X hlB (B.denote L) (List.mem_map_of_mem hL)).1
  have hr₂α_map_sub : ∀ piece ∈ (r₂.pieces α).map (·.map B.denote), ∀ L ∈ piece,
      L ⊆ B.denote rem₂ :=
    map_map_subset fun piece hp L hL => Set.Subset.trans (hr₂α_p_sub piece hp L hL) hW₂α_rem₂
  have hr₁_map_sub : ∀ piece ∈ (r₁.pieces α.opp).map (·.map B.denote), ∀ L ∈ piece,
      L ⊆ B.denote rem :=
    map_map_subset fun piece hp L hL => Set.Subset.trans (hr₁_p_sub piece hp L hL) hW₁rem
  have hr₂o_map_sub : ∀ piece ∈ (r₂.pieces α.opp).map (·.map B.denote), ∀ L ∈ piece,
      L ⊆ B.denote rem₂ :=
    map_map_subset fun piece hp L hL => Set.Subset.trans (hr₂o_p_sub piece hp L hL) hW₂o_rem₂
  have hMopp_iff : ∀ v w,
      G.LayeredMoves (B.denote X) α.opp (pOpp.map (·.map B.denote)) v w ↔
        G.LayeredMoves (B.denote rem) α.opp ((r₁.pieces α.opp).map (·.map B.denote)) v w ∨
        G.LayeredMoves (B.denote rem₂) α.opp ((r₂.pieces α.opp).map (·.map B.denote)) v w ∨
        G.PieceMoves (B.denote X) α.opp (layersB.map B.denote) v w := by
    intro v w
    rw [layeredMoves_pushPiece_iff, List.map_append, layeredMoves_append_iff,
      layeredMoves_subgame_iff hremX hr₁_map_sub, layeredMoves_subgame_iff hrem₂X hr₂o_map_sub]
    tauto
  refine
    { win_valid := fun i => by dsimp only; split_ifs; exact hr₂.win_valid α; exact hunion_v
      pieces_valid := fun i => by
        dsimp only
        split_ifs
        · exact hr₂.pieces_valid α
        · refine pushPiece_forall ?_ hlB_v
          intro piece hp
          rcases List.mem_append.mp hp with h | h
          · exact hr₁.pieces_valid α.opp piece h
          · exact hr₂.pieces_valid α.opp piece h
      pieces_sub := fun i => by
        dsimp only
        split_ifs
        · exact hr₂α_p_sub
        · rw [hunion_d]
          refine pushPiece_forall ?_ (fun L hL => Set.Subset.trans (hlB_sub L hL) Set.subset_union_right)
          intro piece hp L hL
          rcases List.mem_append.mp hp with h | h
          · exact Set.Subset.trans (Set.Subset.trans (hr₁_p_sub piece h L hL) hW₁B) Set.subset_union_right
          · exact Set.Subset.trans (hr₂o_p_sub piece h L hL) Set.subset_union_left
      cover := by
        dsimp only
        have h01 : Player.zero ≠ Player.one := by decide
        have h10 : Player.one ≠ Player.zero := by decide
        cases α
        · simp only [↓reduceIte, h10, hunion_d]
          exact hcover_α
        · simp only [↓reduceIte, h01, hunion_d]
          rw [Set.union_comm]
          exact hcover_α
      disj := by
        dsimp only
        have h01 : Player.zero ≠ Player.one := by decide
        have h10 : Player.one ≠ Player.zero := by decide
        cases α
        · simp only [↓reduceIte, h10, hunion_d]
          exact hdisj_α
        · simp only [↓reduceIte, h01, hunion_d]
          exact hdisj_α.symm
      opp_closed := fun i => by
        dsimp only
        split_ifs with hi
        · subst i
          exact hopp_α
        · intro v hv ho w hw he
          rw [hunion_d] at hv ⊢
          have hi_opp : i = α.opp := (player_ne_iff_eq_opp i α).mp hi
          subst i
          exact hopp_opp v hv ho w hw he
      movesWin := fun i => ?_ }
  by_cases hi : i = α
  · subst i
    simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro v hv ho
      obtain ⟨w, hw, he, hlm⟩ := (hr₂.movesWin α).1 v hv ho
      exact ⟨w, hrem₂X hw, he, (layeredMoves_subgame_iff hrem₂X hr₂α_map_sub).2 hlm⟩
    · intro σ hσ v hv
      have hσ_rem₂ : ∀ x ∈ W₂α, G.owner x = α →
          G.LayeredMoves (B.denote rem₂) α ((r₂.pieces α).map (·.map B.denote)) x (σ x) :=
        fun x hx ho => (layeredMoves_subgame_iff hrem₂X hr₂α_map_sub).1 (hσ x hx ho)
      have hclosed : ∀ x ∈ W₂α, ∀ y, G.Step (B.denote X) α σ x y → y ∈ W₂α := by
        intro x hx y ⟨_, hyX, he, hconf⟩
        by_cases ho : G.owner x = α
        · rw [hconf ho]
          exact (layeredMoves_endpoints (map_map_subset hr₂α_p_sub) (hσ x hx ho)).2
        · exact hopp_α x hx ho y hyX he
      refine ⟨?_, ?_⟩
      · intro w hw
        have hw' : w ∈ W₂α := reflTransGen_closed hclosed hv hw
        exact movesWin_step_of_mem hsub hW₂αX hσ hw'
      · intro p hp0 hp
        have hstay : ∀ n, p n ∈ W₂α := conformingPlay_closed hclosed (hp0 ▸ hv) hp
        have hp_rem₂ : G.ConformingPlay (B.denote rem₂) α σ p := fun n =>
          ⟨hW₂α_rem₂ (hstay n), hW₂α_rem₂ (hstay (n + 1)), (hp n).2.2.1, (hp n).2.2.2⟩
        exact ((hr₂.movesWin α).2 σ hσ_rem₂ v hv).2 p hp0 hp_rem₂
  · have hi_opp : i = α.opp := (player_ne_iff_eq_opp i α).mp hi
    subst i
    simp only [hi, ↓reduceIte, hunion_d]
    have hforces := G.layeredAttractorForces (B.denote X) α.opp W₁ (layersB.map B.denote)
      hsub hW₁X hlB
    have hr₁_not : ∀ v w, v ∉ W₁ →
        ¬ G.LayeredMoves (B.denote rem) α.opp ((r₁.pieces α.opp).map (·.map B.denote)) v w := by
      intro v w hv hm
      exact hv (layeredMoves_endpoints (map_map_subset hr₁_p_sub) hm).1
    have hr₂o_not : ∀ v w, v ∉ W₂o →
        ¬ G.LayeredMoves (B.denote rem₂) α.opp ((r₂.pieces α.opp).map (·.map B.denote)) v w := by
      intro v w hv hm
      exact hv (layeredMoves_endpoints (map_map_subset hr₂o_p_sub) hm).1
    have hlB_not : ∀ v w, v ∉ B.denote AttrB \ W₁ →
        ¬ G.PieceMoves (B.denote X) α.opp (layersB.map B.denote) v w := by
      intro v w hv
      refine not_pieceMoves_of_not_mem_pos fun k hk hpos hvk => ?_
      have hmem := attrLayers_pos_subset hlB k hk hpos hvk
      rw [← hB_d] at hmem
      exact hv hmem
    have hW₂o_notB : ∀ v ∈ W₂o, v ∉ B.denote AttrB := fun v hv => by
      have hv' := hW₂o_rem₂ hv
      rw [hrem₂_d] at hv'
      exact hv'.2
    refine ⟨?_, ?_⟩
    · intro v hv ho
      by_cases hvB : v ∈ B.denote AttrB
      · by_cases hvW₁ : v ∈ W₁
        · obtain ⟨w, hw, he, hlm⟩ := (hr₁.movesWin α.opp).1 v hvW₁ ho
          exact ⟨w, hremX hw, he, (hMopp_iff v w).2 (Or.inl hlm)⟩
        · obtain ⟨w, hpm⟩ := hforces.1 v (hB_d ▸ hvB) hvW₁ ho
          exact ⟨w, hpm.2.1, hpm.2.2.2.1, (hMopp_iff v w).2 (Or.inr (Or.inr hpm))⟩
      · have hv2 : v ∈ W₂o := hv.resolve_right hvB
        obtain ⟨w, hw, he, hlm⟩ := (hr₂.movesWin α.opp).1 v hv2 ho
        exact ⟨w, hrem₂X hw, he, (hMopp_iff v w).2 (Or.inr (Or.inl hlm))⟩
    · intro σ hσ v hv
      have hσ_W₁ : ∀ x ∈ W₁, G.owner x = α.opp →
          G.LayeredMoves (B.denote rem) α.opp ((r₁.pieces α.opp).map (·.map B.denote)) x (σ x) := by
        intro x hx ho
        have hxB : x ∈ B.denote AttrB := hW₁B hx
        have hm := (hMopp_iff x (σ x)).1 (hσ x (Or.inr hxB) ho)
        rcases hm with h1 | h2 | h3
        · exact h1
        · exact absurd h2 (hr₂o_not x (σ x) (fun h => hW₂o_notB x h hxB))
        · exact absurd h3 (hlB_not x (σ x) (fun h => h.2 hx))
      have hσ_B : ∀ x ∈ G.attr (B.denote X) α.opp W₁, x ∉ W₁ → G.owner x = α.opp →
          G.PieceMoves (B.denote X) α.opp (layersB.map B.denote) x (σ x) := by
        intro x hxB hxW₁ ho
        have hxB' : x ∈ B.denote AttrB := hB_d.symm ▸ hxB
        have hm := (hMopp_iff x (σ x)).1 (hσ x (Or.inr hxB') ho)
        rcases hm with h1 | h2 | h3
        · exact absurd h1 (hr₁_not x (σ x) hxW₁)
        · exact absurd h2 (hr₂o_not x (σ x) (fun h => hW₂o_notB x h hxB'))
        · exact h3
      have hσ_W₂ : ∀ x ∈ W₂o, G.owner x = α.opp →
          G.LayeredMoves (B.denote rem₂) α.opp ((r₂.pieces α.opp).map (·.map B.denote)) x (σ x) := by
        intro x hx ho
        have hxB : x ∉ B.denote AttrB := hW₂o_notB x hx
        have hm := (hMopp_iff x (σ x)).1 (hσ x (Or.inl hx) ho)
        rcases hm with h1 | h2 | h3
        · exact absurd h1 (hr₁_not x (σ x) (fun h => hxB (hW₁B h)))
        · exact h2
        · exact absurd h3 (hlB_not x (σ x) (fun h => hxB h.1))
      have hclosed_opp : ∀ x ∈ W₂o ∪ B.denote AttrB, ∀ y,
          G.Step (B.denote X) α.opp σ x y → y ∈ W₂o ∪ B.denote AttrB := by
        intro x hx y ⟨_, hyX, he, hconf⟩
        by_cases ho : G.owner x = α.opp
        · rw [hconf ho]
          rcases (hMopp_iff x (σ x)).1 (hσ x hx ho) with h1 | h2 | h3
          · exact Or.inr (hW₁B (layeredMoves_endpoints (map_map_subset hr₁_p_sub) h1).2)
          · exact Or.inl (layeredMoves_endpoints (map_map_subset hr₂o_p_sub) h2).2
          · exact Or.inr (pieceMoves_endpoints (map_subset hlB_sub) h3).2
        · exact hopp_opp x hx ho y hyX he
      have hclosed_W₁ : ∀ x ∈ W₁, ∀ y, G.Step (B.denote X) α.opp σ x y → y ∈ W₁ := by
        intro x hx y ⟨_, hyX, he, hconf⟩
        by_cases ho : G.owner x = α.opp
        · rw [hconf ho]
          exact (layeredMoves_endpoints (map_map_subset hr₁_p_sub) (hσ_W₁ x hx ho)).2
        · exact hW₁_opp x hx ho y hyX he
      refine ⟨?_, ?_⟩
      · intro w hw
        have hw' : w ∈ W₂o ∪ B.denote AttrB := reflTransGen_closed hclosed_opp hv hw
        exact movesWin_step_of_mem hsub hWoppX hσ hw'
      · intro p hp0 hp
        have hstay_opp : ∀ n, p n ∈ W₂o ∪ B.denote AttrB :=
          conformingPlay_closed hclosed_opp (hp0 ▸ hv) hp
        by_cases hex : ∃ n, p n ∈ B.denote AttrB
        · obtain ⟨n₀, hn₀⟩ := hex
          have hq₁ : G.ConformingPlay (B.denote X) α.opp σ (p.drop n₀) :=
            conformingPlay_drop hp n₀
          have hq₁0 : (p.drop n₀) 0 ∈ G.attr (B.denote X) α.opp W₁ := by
            simpa [ωSequence.get_drop, hB_d] using hn₀
          obtain ⟨m, hm⟩ := hforces.2 σ hσ_B (p.drop n₀) hq₁ hq₁0
          simp only [ωSequence.get_drop] at hm
          set N := n₀ + m
          have hq₂ : G.ConformingPlay (B.denote X) α.opp σ (p.drop N) :=
            conformingPlay_drop hp N
          have hq₂0 : (p.drop N) 0 ∈ W₁ := by simpa [ωSequence.get_drop] using hm
          have hstay_W₁ : ∀ t, (p.drop N) t ∈ W₁ :=
            conformingPlay_closed hclosed_W₁ hq₂0 hq₂
          have hq₂_rem : G.ConformingPlay (B.denote rem) α.opp σ (p.drop N) := fun t =>
            ⟨hW₁rem (hstay_W₁ t), hW₁rem (hstay_W₁ (t + 1)), (hq₂ t).2.2.1, (hq₂ t).2.2.2⟩
          have hwin := ((hr₁.movesWin α.opp).2 σ hσ_W₁ ((p.drop N) 0) hq₂0).2 (p.drop N) rfl hq₂_rem
          exact (G.playWonBy_drop α.opp p N).mp hwin
        · push Not at hex
          have hstay_W₂ : ∀ n, p n ∈ W₂o := fun n => (hstay_opp n).resolve_right (hex n)
          have hp_rem₂ : G.ConformingPlay (B.denote rem₂) α.opp σ p := fun n =>
            ⟨hW₂o_rem₂ (hstay_W₂ n), hW₂o_rem₂ (hstay_W₂ (n + 1)), (hp n).2.2.1, (hp n).2.2.2⟩
          have hv₂ : v ∈ W₂o := hp0 ▸ hstay_W₂ 0
          exact ((hr₂.movesWin α.opp).2 σ hσ_W₂ v hv₂).2 p hp0 hp_rem₂

/-! ### Main strong-induction theorem and headline corollary -/

private theorem zielonkaLayeredAux_inv {G : Game V} [Finite V] {O : SetOps S}
    (B : BaseSetModel V G O) (alg : AttractorAlg)
    (hcard : ∀ a, B.Valid a → O.card a = (B.denote a).ncard)
    (hprios_valid : ∀ p ∈ O.prios, B.Valid p.2)
    (hprios_denote : ∀ p ∈ O.prios, B.denote p.2 = {v | G.prio v = p.1})
    (hprios_cover : ∀ v : V, ∃ p ∈ O.prios, G.prio v = p.1)
    (hSat : alg = .saturation → ∀ (X' U' : S) (α : Player),
      B.Valid X' → B.Valid U' → G.IsSubgame (B.denote X') → B.denote U' ⊆ B.denote X' →
      let res := attrSaturation O X' α U' O.empty
      B.Valid res.1 ∧ (∀ L ∈ res.2, B.Valid L) ∧
        B.denote res.1 = G.attr (B.denote X') α (B.denote U') ∧
        G.AttrLayers (B.denote X') α (B.denote U') (res.2.map B.denote)) :
    ∀ (n : ℕ) (X : S), O.card X = n → B.Valid X → G.IsSubgame (B.denote X) →
      ZielonkaInv B X (zielonkaLayeredAux O alg X) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X hn hX hsub
    rw [zielonkaLayeredAux]
    by_cases hXe : O.isEmpty X = true
    · simp only [hXe, ↓reduceIte]
      exact ZielonkaInv.empty B ((B.isEmpty_iff hX).mp hXe)
    · have hXf : O.isEmpty X = false := Bool.eq_false_iff.mpr hXe
      have hXne : (B.denote X).Nonempty := (B.isEmpty_false_iff hX).mp hXf
      simp only [hXf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨d, U, hmp, hU_v, hU_d, hU_ne, hmax⟩ :=
        maxPrioBlock_spec B hprios_valid hprios_denote hprios_cover hX hXne
      rw [hmp]
      dsimp only
      set α := Player.ofPrio d
      have hUX : B.denote U ⊆ B.denote X := by rw [hU_d]; exact fun v hv => hv.1
      have hAttrA := runAttractor_correct_base B alg hSat X α U hX hU_v hsub hUX
      generalize hresA : runAttractor O alg X α U O.empty = resA at hAttrA ⊢
      obtain ⟨A, layersA⟩ := resA
      obtain ⟨hA_v, hlA_v, hA_d, hlA⟩ := hAttrA
      dsimp only
      set rem := O.diff X A
      have hrem_v : B.Valid rem := B.diff_valid X A hX hA_v
      have hrem_d : B.denote rem = B.denote X \ B.denote A := B.diff_denote X A hX hA_v
      have hrem_sub : G.IsSubgame (B.denote rem) := by
        rw [hrem_d, hA_d]
        exact (G.attractorCorrect (B.denote X) α (B.denote U) hsub hUX).2.1
      have hlt₁ : O.card rem < O.card X := by
        rw [hcard rem hrem_v, hcard X hX, hrem_d]
        obtain ⟨u, huU⟩ := hU_ne
        have huA : u ∈ B.denote A := hA_d ▸ G.subset_attr (B.denote X) α (B.denote U) huU
        refine Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => ?_⟩ (B.denote_finite X hX)
        exact (h (hUX huU)).2 huA
      simp only [hlt₁, ↓reduceDIte]
      have hr₁ : ZielonkaInv B rem (zielonkaLayeredAux O alg rem) :=
        ih (O.card rem) (hn ▸ hlt₁) rem rfl hrem_v hrem_sub
      set r₁ := zielonkaLayeredAux O alg rem
      by_cases hemp : O.isEmpty (r₁.win α.opp) = true
      · simp only [hemp, ↓reduceIte]
        have hemp_d : B.denote (r₁.win α.opp) = ∅ :=
          (B.isEmpty_iff (hr₁.win_valid α.opp)).mp hemp
        exact zielonkaLayeredAux_then_inv B hX hsub hU_v hU_d hmax hA_d hlA_v hlA hrem_d hr₁ hemp_d
      · have hemp_f : O.isEmpty (r₁.win α.opp) = false := Bool.eq_false_iff.mpr hemp
        have hW₁_ne : (B.denote (r₁.win α.opp)).Nonempty :=
          (B.isEmpty_false_iff (hr₁.win_valid α.opp)).mp hemp_f
        simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
        have hW₁X : B.denote (r₁.win α.opp) ⊆ B.denote X :=
          Set.Subset.trans (hr₁.win_sub α.opp) (by rw [hrem_d]; exact Set.sdiff_subset)
        have hAttrB := runAttractor_correct_base B alg hSat X α.opp (r₁.win α.opp)
          hX (hr₁.win_valid α.opp) hsub hW₁X
        generalize hresB : runAttractor O alg X α.opp (r₁.win α.opp) O.empty = resB at hAttrB ⊢
        obtain ⟨AttrB, layersB⟩ := resB
        obtain ⟨hB_v, hlB_v, hB_d, hlB⟩ := hAttrB
        dsimp only
        set rem₂ := O.diff X AttrB
        have hrem₂_v : B.Valid rem₂ := B.diff_valid X AttrB hX hB_v
        have hrem₂_d : B.denote rem₂ = B.denote X \ B.denote AttrB := B.diff_denote X AttrB hX hB_v
        have hrem₂_sub : G.IsSubgame (B.denote rem₂) := by
          rw [hrem₂_d, hB_d]
          exact (G.attractorCorrect (B.denote X) α.opp (B.denote (r₁.win α.opp)) hsub hW₁X).2.1
        have hlt₂ : O.card rem₂ < O.card X := by
          rw [hcard rem₂ hrem₂_v, hcard X hX, hrem₂_d]
          obtain ⟨u, huW⟩ := hW₁_ne
          have huB : u ∈ B.denote AttrB :=
            hB_d ▸ G.subset_attr (B.denote X) α.opp (B.denote (r₁.win α.opp)) huW
          refine Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => ?_⟩ (B.denote_finite X hX)
          exact (h (hW₁X huW)).2 huB
        simp only [hlt₂, ↓reduceDIte]
        have hr₂ : ZielonkaInv B rem₂ (zielonkaLayeredAux O alg rem₂) :=
          ih (O.card rem₂) (hn ▸ hlt₂) rem₂ rfl hrem₂_v hrem₂_sub
        exact zielonkaLayeredAux_else_inv B hsub hUX hA_d hrem_d hr₁ hB_v hB_d hlB_v hlB
          hrem₂_d hr₂

/-- Correctness of `zielonkaLayeredAux` over a `BaseSetModel` (reused by `VerifyStrategy_Proofs`). -/
private theorem zielonkaLayeredAux_correct_base (G : Game V) [Finite V] (O : SetOps S)
    (B : BaseSetModel V G O) (alg : AttractorAlg) (X : S)
    (hcard : ∀ a, B.Valid a → O.card a = (B.denote a).ncard)
    (hprios_valid : ∀ p ∈ O.prios, B.Valid p.2)
    (hprios_denote : ∀ p ∈ O.prios, B.denote p.2 = {v | G.prio v = p.1})
    (hprios_cover : ∀ v : V, ∃ p ∈ O.prios, G.prio v = p.1)
    (hSat : alg = .saturation → ∀ (X' U' : S) (α : Player),
      B.Valid X' → B.Valid U' → G.IsSubgame (B.denote X') → B.denote U' ⊆ B.denote X' →
      let res := attrSaturation O X' α U' O.empty
      B.Valid res.1 ∧ (∀ L ∈ res.2, B.Valid L) ∧
        B.denote res.1 = G.attr (B.denote X') α (B.denote U') ∧
        G.AttrLayers (B.denote X') α (B.denote U') (res.2.map B.denote))
    (hX : B.Valid X) (hsub : G.IsSubgame (B.denote X)) :
    let sol := zielonkaLayeredAux O alg X
    (∀ i, B.Valid (sol.win i)) ∧
    (∀ i, ∀ piece ∈ sol.pieces i, ∀ L ∈ piece, B.Valid L) ∧
    (∀ i, ∀ piece ∈ sol.pieces i, ∀ L ∈ piece, B.denote L ⊆ B.denote (sol.win i)) ∧
    B.denote (sol.win .zero) ∪ B.denote (sol.win .one) = B.denote X ∧
    Disjoint (B.denote (sol.win .zero)) (B.denote (sol.win .one)) ∧
    ∀ i, G.MovesWin (B.denote X) i
      (G.LayeredMoves (B.denote X) i ((sol.pieces i).map (·.map B.denote)))
      (B.denote (sol.win i)) := by
  have h := zielonkaLayeredAux_inv B alg hcard hprios_valid hprios_denote hprios_cover hSat
    (O.card X) X rfl hX hsub
  exact ⟨h.win_valid, h.pieces_valid, h.pieces_sub, h.cover, h.disj, h.movesWin⟩

theorem zielonkaLayeredCorrect (G : Game V) [Finite V] (O : SetOps S) (M : SetModel V G O)
    (alg : AttractorAlg) : ZielonkaLayeredCorrect G O M alg := by
  have hsub : G.IsSubgame (M.toBase.denote O.allVertices) := by
    intro v _
    obtain ⟨w, hw⟩ := G.total v
    exact ⟨w, by simp [SetModel.toBase, M.allVertices_denote], hw⟩
  obtain ⟨hv, hpv, _, hcov, hdisj, hmw⟩ :=
    zielonkaLayeredAux_correct_base G O M.toBase alg O.allVertices
      M.card_eq M.prios_valid M.prios_denote M.prios_cover
      (fun _ X' U' α => attrSaturationCorrect G O M X' α U')
      M.allVertices_valid hsub
  dsimp only [SetModel.toBase] at hv hpv hcov hdisj hmw
  rw [M.allVertices_denote] at hcov hmw
  exact ⟨hv, hpv, hcov, hdisj, hmw⟩

end MercLib.ParityGame
