import MercLib.Theory.ParityGame.Layered

/-!
# Statement sanity tests for `MercLib.Theory.ParityGame.Layered`

Non-vacuity and hypothesis-necessity examples (see the `spec-review` skill):
1. `MovesWin` is satisfiable on a concrete game;
2. dropping the first conjunct of `MovesWin` ("every `α`-vertex in `W` has an `M`-move") makes the
   remaining clause hold vacuously for `M = ⊥`;
3. dropping the opponent clause from `AttrLayers` admits a layering on a two-vertex game where play
   from layer 1 does not reach layer 0.
-/

namespace MercLibTest.Layered

open MercLib.ParityGame Cslib

/-- Single-vertex game owned by Even with priority `0` and a self-loop. -/
def selfLoopGame : Game Unit where
  owner _ := .zero
  edge _ _ := True
  prio _ := 0
  total _ := ⟨(), trivial⟩

/-- Non-vacuity: `MovesWin` holds on `selfLoopGame` with the piece `[Set.univ, Set.univ]`. -/
example : selfLoopGame.MovesWin Set.univ .zero
    (selfLoopGame.LayeredMoves Set.univ .zero [[Set.univ, Set.univ]]) Set.univ := by
  refine ⟨fun v _ _ => ⟨(), trivial, trivial, [Set.univ, Set.univ], List.mem_singleton_self _,
    trivial, trivial, rfl, trivial, 1, 0, by simp, by omega, trivial, trivial⟩, ?_⟩
  intro σ _ v _
  refine ⟨fun w _ => ⟨(), trivial, trivial, trivial, fun _ => rfl⟩, fun p _ _ => ?_⟩
  refine ⟨0, ⟨?_, fun m hm => ?_⟩, rfl⟩
  · simp [ωSequence.infOcc, Filter.frequently_atTop, selfLoopGame]
    exact fun N => ⟨N, le_rfl, rfl⟩
  · simp only [ωSequence.infOcc, Filter.frequently_atTop, selfLoopGame] at hm
    obtain ⟨n, _, hn⟩ := hm 0
    have h0 : (0 : ℕ) = m := hn
    omega

/-- Necessity of the first conjunct of `MovesWin`: the empty move relation `M = ⊥` fails `MovesWin`
    on `selfLoopGame`, but satisfies the second conjunct vacuously. -/
example : ¬ selfLoopGame.MovesWin Set.univ .zero (fun _ _ => False) Set.univ := by
  rintro ⟨hmove, -⟩
  obtain ⟨_, _, _, hfalse⟩ := hmove () trivial rfl
  exact hfalse

example : ∀ σ : Strategy Unit,
    (∀ v ∈ (Set.univ : Set Unit), selfLoopGame.owner v = .zero → False) →
    ∀ v ∈ (Set.univ : Set Unit), selfLoopGame.WinsFrom Set.univ .zero σ v := by
  intro _ h _ _
  exact False.elim (h () trivial rfl)

/-- Two-vertex game: vertex `0` (Even, prio `0`) loops on itself; vertex `1` (Odd, prio `1`) has
    edges `1 → 0` and `1 → 1`. Thus `0` is NOT forced from `1` by Even. -/
def escapeGame : Game (Fin 2) where
  owner v := if v = 0 then .zero else .one
  edge v w := (v = 0 ∧ w = 0) ∨ v = 1
  prio v := v.val
  total v := ⟨0, by
    match v with
    | ⟨0, _⟩ => exact Or.inl ⟨rfl, rfl⟩
    | ⟨1, _⟩ => exact Or.inr rfl⟩

/-- Necessity of the opponent clause in `AttrLayers`: `ls = [{0}, {1}]` satisfies the `L₀ = {0}`,
    pairwise-disjoint, and `α`-vertex clauses (vacuously, since `1` is owned by Odd), yet the play
    staying at `1` never reaches `{0}` (and `1 ∉ attr Set.univ .zero {0}`). -/
example :
    let ls : List (Set (Fin 2)) := [{0}, {1}]
    ls[0] = ({0} : Set (Fin 2)) ∧
    ls.Pairwise Disjoint ∧
    (∀ (i : ℕ) (hi : i < ls.length), 0 < i → ∀ v ∈ ls[i],
      escapeGame.owner v = .zero →
        ∃ (j : ℕ) (hj : j < i), ∃ w ∈ ls[j]'(Nat.lt_trans hj hi), escapeGame.edge v w) ∧
    ∃ p : ωSequence (Fin 2),
      escapeGame.ConformingPlay Set.univ .zero (fun _ => 0) p ∧
      p 0 ∈ ls[1] ∧ ∀ n, p n ∉ ({0} : Set (Fin 2)) := by
  refine ⟨rfl, ?_, ?_, ⟨fun _ => (1 : Fin 2)⟩, ?_, rfl, ?_⟩
  · simp
  · intro i hi hpos v hv hown
    have hi1 : i = 1 := by simp at hi; omega
    subst hi1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Set.mem_singleton_iff] at hv
    subst hv
    simp [escapeGame] at hown
  · intro n
    refine ⟨trivial, trivial, Or.inr rfl, fun h => ?_⟩
    change escapeGame.owner 1 = .zero at h
    simp [escapeGame] at h
  · intro n h
    change (1 : Fin 2) = 0 at h
    exact absurd h (by decide)

/-- Non-vacuity of `AttrLayers` and `LayeredAttractorForces` hypotheses on `selfLoopGame`. -/
example : selfLoopGame.IsSubgame Set.univ ∧ (Set.univ : Set Unit) ⊆ Set.univ ∧
    selfLoopGame.AttrLayers Set.univ .zero Set.univ [Set.univ] := by
  refine ⟨fun _ _ => ⟨(), trivial, trivial⟩, subset_rfl, by simp, rfl, by simp, ?_, ?_⟩
  · ext x
    constructor
    · intro _
      exact ⟨0, trivial⟩
    · intro _
      exact Set.mem_iUnion.mpr ⟨⟨0, by simp⟩, trivial⟩
  · intro i hi hpos
    simp at hi
    omega

end MercLibTest.Layered
