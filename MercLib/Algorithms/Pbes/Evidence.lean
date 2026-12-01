module

public import MercLib.Theory.Pbes.Evidence

@[expose] public section

/-!
# Two-phase evidence generation

The algorithm `SolveWithEvidence` of merc, the two-phase approach of
[A. Stramaglia, J.J.A. Keiren, M. Laveaux and T.A.C. Willemse, *Efficient Evidence Generation
for Modal µ-Calculus Model Checking*][Stramaglia2025], Section 3, with merc's `guided` in place of
the paper's `combine` (see `MercLib.Theory.Pbes.Evidence`):

1. Solve the core. The solver returns a proof graph `G` or a refutation graph `G` of the initial
   instantiation.
2. If it is a proof graph, solve `guided(true(E), G)`; otherwise solve the dual of
   `guided(true(Ē), G)`, where `Ē` is the dual of `E`, whose refutation graphs keep only the
   counterexample information and the dependencies of `G`.
3. The second solution must agree with the first; its graph is the evidence, and its `Z⁺` (or
   `Z⁻`) vertices are the transitions of the witness (or counterexample).

The solver is a parameter. merc instantiates the equation system into a parity game and solves it
with Zielonka's algorithm; the proof graph is induced by the winner's strategy. That connection
is not formalised here.

See [Evidence generation](https://mercorg.github.io/merc-website/model-checking/pbes/evidence/#algorithm).

## Main definitions

- `Answer`, `Solver`, `SolverCorrect`: a solver that returns a proof graph or a refutation
  graph of an instantiation.
- `Result`, `solveWithEvidence`: the algorithm.

## Main statements

- `SolveWithEvidenceCorrect`: the returned graph is a proof graph of `E` when the instantiation
  holds, and a refutation graph otherwise.
- `SolveWithEvidenceSucceeds`: the two phases always agree.

## References

- [A. Stramaglia, J.J.A. Keiren, M. Laveaux and T.A.C. Willemse, *Efficient Evidence Generation
  for Modal µ-Calculus Model Checking*][Stramaglia2025]
-/

namespace MercLib.Evidence

variable {A : Type*}

/-- The answer of a solver for an instantiation: a proof graph or a refutation graph. -/
inductive Answer (A : Type*) where
  | proof (G : Graph A)
  | refutation (G : Graph A)

/-- A solver for the instantiation `a` of an equation system. -/
abbrev Solver (A : Type*) := Bes A → A → Answer A

/-- The solver returns a proof graph or a refutation graph that contains the instantiation. This
quantifies over every equation system on `A`; for a finite `A` such a solver exists, since every
finite equation system is determined. -/
def SolverCorrect (S : Solver A) : Prop :=
  ∀ B a, match S B a with
    | .proof G => IsProofGraph B G ∧ a ∈ G.V
    | .refutation G => IsRefutationGraph B G ∧ a ∈ G.V

/-- The evidence for the solution of an instantiation: whether it holds, the proof graph or
refutation graph, and the evidence instantiations in it. -/
structure Result (A : Type*) where
  holds : Bool
  graph : Graph A
  evidence : Set A

/-- **SolveWithEvidence.** Two-phase evidence generation for the instantiation `a` of `B`, or
`none` if the two phases disagree. -/
def solveWithEvidence (S : Solver A) (B : Bes A) (a : A) : Option (Result A) := do
  match S B.core a with
  | .proof G =>
    match S (guided B.trueE G) a with
    | .proof G' => return ⟨true, G', {b | b ∈ G'.V ∧ B.kind b = .pos}⟩
    | .refutation _ => none
  | .refutation G =>
    match S (guided B.dual.trueE G).dual a with
    | .refutation G' => return ⟨false, G', {b | b ∈ G'.V ∧ B.kind b = .neg}⟩
    | .proof _ => none

/-- Contract: the returned graph contains `a`, and it is a proof graph of `B` if `a` holds and a
refutation graph of `B` otherwise. -/
def SolveWithEvidenceCorrect (S : Solver A) (B : Bes A) (a : A) : Prop :=
  SolverCorrect S → B.Encoded → ∀ r, solveWithEvidence S B a = some r →
    a ∈ r.graph.V ∧ (r.holds = true → IsProofGraph B r.graph) ∧
      (r.holds = false → IsRefutationGraph B r.graph)

/-- Contract: for an instantiation other than an evidence variable, the two phases agree, so the
algorithm returns evidence. -/
def SolveWithEvidenceSucceeds (S : Solver A) (B : Bes A) (a : A) : Prop :=
  SolverCorrect S → B.Encoded → B.kind a = .core → ∃ r, solveWithEvidence S B a = some r

end MercLib.Evidence
