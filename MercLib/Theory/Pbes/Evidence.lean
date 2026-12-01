module

public import Mathlib.Data.Set.Basic

@[expose] public section

/-!
# Evidence generation for PBESs

The two-phase evidence generation of [A. Stramaglia, J.J.A. Keiren, M. Laveaux and
T.A.C. Willemse, *Efficient Evidence Generation for Modal µ-Calculus Model Checking*][Stramaglia2025],
Section 3: the core `core(E)` (Definition 7), the PBES `true(E)` that keeps only the witness
information (Definition 8), and the PBES `combine(E, G)` that keeps only the dependencies of a
proof graph `G` (Definition 9), with the paper's Lemmas 1 and 2, Proposition 1 and Theorem 2.

The theory is stated for the instantiation of a PBES: an equation system whose unknowns `A` are
the instantiations `X(v)` of `sig(E)`, and whose right-hand side `rhs (X(v))` is the semantics
`η ↦ ⟦φ_X⟧ η δ[v/d_X]` of the right-hand side of `X` at `v`, a monotone predicate on predicate
environments `η : A → Prop`. Definitions 4 to 9 of the paper only use the right-hand sides through
this semantics, so data, quantifiers and the lifting `λd. φ` disappear: the substitution
`Y := λe. ⋀_{v ∈ V_X} (d_X ≈ v ⇒ e ∈ E_{X(v),Y} ∧ Y(e))` of Definition 9, evaluated at `d_X = v`,
is the environment that keeps `Y(w)` if `X(v) ∈ V` and `⟨X(v), Y(w)⟩ ∈ E`, makes it false if
`X(v) ∈ V` and the edge is absent, and makes it true if `X(v) ∉ V` (the empty conjunction).

Theorem 2 of the paper, *every proof graph of `combine(true(E), G)` is a proof graph of `E`*,
does not hold as stated: a proof graph of `combine(true(E), G)` may contain an instantiation
outside `G`, whose dependencies the empty conjunction replaces by `true` (`CombineUnsound`).
It holds for the proof graphs whose instantiations other than the evidence variables are in `G`
(`CombineSound`), which covers the proof graphs reachable from `G`. merc replaces a dependency
outside `G` by `false` instead (`guided`), for which the theorem holds without that restriction
(`GuidedSound`), and Proposition 1 holds as well (`GuidedExtends`).

See [Evidence generation](https://mercorg.github.io/merc-website/model-checking/pbes/evidence/).

## Main definitions

- `Kind`, `Bes`, `Bes.Encoded`: an instantiated PBES whose unknowns are an ordinary
  instantiation or a `Zpos`/`Zneg` evidence variable, with constant evidence equations.
- `Graph`, `IsProofGraph`, `IsRefutationGraph`, `Holds`: proof graphs and refutation graphs
  (Definition 4 and its dual) and the semantics (Definition 5).
- `Bes.core`, `Bes.trueE`, `combine`, `guided`: Definitions 7, 8 and 9, and merc's variant of
  Definition 9.
- `Bes.dual`: the dual equation system, whose proof graphs are the refutation graphs.

## Main statements

- `CorePreserves`, `TruePreserves`: Lemmas 1 and 2.
- `CombineExtends`, `GuidedExtends`: Proposition 1, for `combine` and for `guided`.
- `CombineUnsound`: Theorem 2 fails as stated.
- `CombineSound`, `GuidedSound`: Theorem 2, restricted to the instantiations of `G`, and for
  `guided`.
- `Consistent`: no instantiation is in both a proof graph and a refutation graph.

## References

- [A. Stramaglia, J.J.A. Keiren, M. Laveaux and T.A.C. Willemse, *Efficient Evidence Generation
  for Modal µ-Calculus Model Checking*][Stramaglia2025]
-/

namespace MercLib.Evidence

/-- The role of an instantiation: an ordinary instantiation, or one of the evidence variables
`Zpos` (`Z⁺`, a witness) and `Zneg` (`Z⁻`, a counterexample). -/
inductive Kind where
  | core
  | pos
  | neg
  deriving DecidableEq

/-- Exchanges `pos` and `neg`. -/
def Kind.swap : Kind → Kind
  | .core => .core
  | .pos => .neg
  | .neg => .pos

/-- An instantiated PBES: the right-hand side `rhs a` of every instantiation `a` as a monotone
predicate on predicate environments, and the rank of the equation of `a`. -/
structure Bes (A : Type*) where
  kind : A → Kind
  rhs : A → (A → Prop) → Prop
  rank : A → ℕ
  mono : ∀ a (η η' : A → Prop), (∀ b, η b → η' b) → rhs a η → rhs a η'

/-- A directed graph `G = (V, E)` on instantiations. -/
structure Graph (A : Type*) where
  V : Set A
  E : A → A → Prop
  edge_mem : ∀ a b, E a b → a ∈ V ∧ b ∈ V

variable {A : Type*}

/-- The evidence equations are `νZ⁺ = true` and `µZ⁻ = false`. -/
def Bes.Encoded (B : Bes A) : Prop :=
  (∀ a η, B.kind a = .pos → B.rhs a η) ∧ (∀ a η, B.kind a = .neg → ¬ B.rhs a η)

/-- An infinite path through `G`. -/
def Graph.IsPath (G : Graph A) (p : ℕ → A) : Prop :=
  ∀ n, G.E (p n) (p (n + 1))

/-- `n` occurs infinitely often in `s`. -/
def InfOften (s : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ N, ∃ k ≥ N, s k = n

/-- `n` is the least number that occurs infinitely often in `s`. -/
def MinInf (s : ℕ → ℕ) (n : ℕ) : Prop :=
  InfOften s n ∧ ∀ m, InfOften s m → n ≤ m

/-- **Definition 4.** `G` is a proof graph of `B`: the successors of every vertex make its
right-hand side true, and on every infinite path the least rank that occurs infinitely often is
even. -/
def IsProofGraph (B : Bes A) (G : Graph A) : Prop :=
  (∀ a ∈ G.V, B.rhs a (G.E a)) ∧
  ∀ p, G.IsPath p → ∃ n, MinInf (fun k => B.rank (p k)) n ∧ n % 2 = 0

/-- The dual of Definition 4. `G` is a refutation graph of `B`: the successors of every vertex,
taken to be false and all other instantiations true, make its right-hand side false, and on every
infinite path the least rank that occurs infinitely often is odd. -/
def IsRefutationGraph (B : Bes A) (G : Graph A) : Prop :=
  (∀ a ∈ G.V, ¬ B.rhs a (fun b => ¬ G.E a b)) ∧
  ∀ p, G.IsPath p → ∃ n, MinInf (fun k => B.rank (p k)) n ∧ n % 2 = 1

/-- **Definition 5.** `a` is true in `B` iff it is a vertex of a proof graph. -/
def Holds (B : Bes A) (a : A) : Prop :=
  ∃ G, IsProofGraph B G ∧ a ∈ G.V

/-- The equation system whose right-hand sides read the environment through `σ a`. -/
def Bes.withEnv (B : Bes A) (σ : A → (A → Prop) → A → Prop)
    (hσ : ∀ a (η η' : A → Prop), (∀ b, η b → η' b) → ∀ b, σ a η b → σ a η' b) : Bes A where
  kind := B.kind
  rhs a η := B.rhs a (σ a η)
  rank := B.rank
  mono a η η' h := B.mono a _ _ (hσ a η η' h)

/-- The environment of `core(E)`: `Z⁺` is true and `Z⁻` false. -/
def Bes.coreEnv (B : Bes A) (η : A → Prop) (b : A) : Prop :=
  match B.kind b with
  | .core => η b
  | .pos => True
  | .neg => False

/-- **Definition 7.** `core(E)`: every `Z⁺` is replaced by `true` and every `Z⁻` by `false`. -/
def Bes.core (B : Bes A) : Bes A :=
  B.withEnv (fun _ η => B.coreEnv η) fun _ η η' h b => by
    unfold Bes.coreEnv
    cases B.kind b <;> simp only [imp_self]
    exact h b

/-- **Definition 8.** `true(E)`: every `Z⁻` is replaced by `false`. -/
def Bes.trueE (B : Bes A) : Bes A :=
  B.withEnv (fun _ η b => B.kind b ≠ .neg ∧ η b) fun _ _ _ h b hb => ⟨hb.1, h b hb.2⟩

/-- **Definition 9.** `combine(E, G)`: in the right-hand side of `a`, an instantiation `b` other
than an evidence variable is kept if `⟨a, b⟩` is an edge of `G`, is `false` if `a` is a vertex of
`G` and `⟨a, b⟩` is not an edge, and is `true` if `a` is not a vertex of `G`. -/
def combine (B : Bes A) (G : Graph A) : Bes A :=
  B.withEnv (fun a η b => if B.kind b = .core then (a ∈ G.V → G.E a b ∧ η b) else η b)
    fun _ _ _ h b hb => by by_cases hc : B.kind b = .core <;> simp_all

/-- merc's variant of Definition 9: an instantiation `b` other than an evidence variable is kept
in the right-hand side of `a` if `⟨a, b⟩` is an edge of `G`, and is `false` otherwise. -/
def guided (B : Bes A) (G : Graph A) : Bes A :=
  B.withEnv (fun a η b => if B.kind b = .core then G.E a b ∧ η b else η b)
    fun _ _ _ h b hb => by by_cases hc : B.kind b = .core <;> simp_all

/-- The dual equation system: the right-hand sides are negated and dualised, `Z⁺` and `Z⁻` are
exchanged, and the ranks are shifted by one. Its proof graphs are the refutation graphs of `B`. -/
def Bes.dual (B : Bes A) : Bes A where
  kind a := (B.kind a).swap
  rhs a η := ¬ B.rhs a (fun b => ¬ η b)
  rank a := B.rank a + 1
  mono a _ _ h hη hB := hη (B.mono a _ _ (fun b hb hηb => hb (h b hηb)) hB)

/-- **Lemma 1.** The core has the same solution for the instantiations other than the evidence
variables. -/
def CorePreserves (B : Bes A) : Prop :=
  B.Encoded → ∀ a, B.kind a = .core → (Holds B a ↔ Holds B.core a)

/-- **Lemma 2.** `true(E)` has the same solution as the core for the instantiations other than
the evidence variables. -/
def TruePreserves (B : Bes A) : Prop :=
  B.Encoded → ∀ a, B.kind a = .core → (Holds B.core a ↔ Holds B.trueE a)

/-- **Proposition 1.** Every proof graph `G` of the core extends to a proof graph of
`combine(true(E), G)` that contains the vertices and edges of `G` between instantiations other
than the evidence variables. The paper's `G'` also keeps the edges of `G` that leave a `Z⁺`
vertex, which can close a cycle that violates the parity condition; it does not occur when `G`
has no such edges, as for the proof graphs that a solver returns. -/
def CombineExtends (B : Bes A) : Prop :=
  B.Encoded → ∀ G, IsProofGraph B.core G → ∃ G', IsProofGraph (combine B.trueE G) G' ∧
    (∀ a ∈ G.V, B.kind a = .core → a ∈ G'.V) ∧
    ∀ a b, G.E a b → B.kind a = .core → B.kind b = .core → G'.E a b

/-- Proposition 1 for merc's `guided`. -/
def GuidedExtends (B : Bes A) : Prop :=
  B.Encoded → ∀ G, IsProofGraph B.core G → ∃ G', IsProofGraph (guided B.trueE G) G' ∧
    (∀ a ∈ G.V, B.kind a = .core → a ∈ G'.V) ∧
    ∀ a b, G.E a b → B.kind a = .core → B.kind b = .core → G'.E a b

/-- **Theorem 2 fails as stated.** There is an equation system `µX = X` with a proof graph `G`
of its core, the empty graph, and a proof graph of `combine(true(E), G)` that is not a proof
graph of `E`. -/
def CombineUnsound : Prop :=
  ∃ (B : Bes Unit) (G G' : Graph Unit), B.Encoded ∧ IsProofGraph B.core G ∧
    IsProofGraph (combine B.trueE G) G' ∧ ¬ IsProofGraph B G'

/-- **Theorem 2**, restricted to proof graphs of `combine(true(E), G)` whose vertices other than
the evidence variables are vertices of `G`: those are proof graphs of `E`. The paper also assumes
that `G` is a proof graph of the core, which the statement does not need. -/
def CombineSound (B : Bes A) : Prop :=
  B.Encoded → ∀ G G', IsProofGraph (combine B.trueE G) G' →
    (∀ a ∈ G'.V, B.kind a = .core → a ∈ G.V) → IsProofGraph B G'

/-- Theorem 2 for merc's `guided`: every proof graph of `guided(true(E), G)` is a proof graph of
`E`, for every graph `G`. -/
def GuidedSound (B : Bes A) : Prop :=
  ∀ G G', IsProofGraph (guided B.trueE G) G' → IsProofGraph B G'

/-- No instantiation is a vertex of both a proof graph and a refutation graph. -/
def Consistent (B : Bes A) : Prop :=
  ∀ P R a, IsProofGraph B P → IsRefutationGraph B R → a ∈ P.V → a ∈ R.V → False

end MercLib.Evidence
