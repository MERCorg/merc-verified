import MercLib.Theory.Pbes.SymmetryDetection
import MercLib.Theory.Pbes.Evidence
import MercLib.Algorithms.Pbes.Evidence

/-!
# Comparator challenge: symmetry detection and evidence generation for PBESs (human-vetted)

The headline theorems of `MercLib/Theory/Pbes/` and `MercLib/Algorithms/Pbes/`, stated with `sorry` against the human-vetted
spec file only; `lake comparator` checks them against the solution module `MercLib` (see
`Challenges.Refinement`).

Every statement must be written exactly as in the proof files (binder names and binder kinds
included): the comparison is syntactic, not up to definitional unfolding.
-/

namespace MercLib.Symmetry

variable {F P : Type} {n : ℕ}

/-! ## The directed SDG -/

/-- **Automorphisms restrict to parameter permutations.** For every automorphism `h` of the
directed SDG of `E` there is a permutation `π` of the parameters with `h(d_k) = d_{π(k)}` for
every `k`. See `RestrictionExists` (`Theory/Pbes/SymmetryDetection.lean`). -/
theorem restrictionExists (comm : F → Prop) (E : Pbes F P n) : RestrictionExists comm E := sorry

/-- **Automorphisms fix right-hand sides (Lemma 1).** If `E` is well-formed (one equation per
predicate variable, and one argument per parameter in every PVI), then every automorphism of the
directed SDG of `E` maps the vertex of every right-hand side `φ_X` to itself. See `RhsFixed`
(`Theory/Pbes/SymmetryDetection.lean`). -/
theorem rhsFixed (comm : F → Prop) (E : Pbes F P n) : RhsFixed comm E := sorry

/-- **Automorphisms preserve size (Lemma 2).** If `E` is well-formed, then every automorphism of
the directed SDG of `E` maps every subformula and parameter `φ` to a formula `ψ` with
`|ψ| = |φ|`. See `SizePreserved` (`Theory/Pbes/SymmetryDetection.lean`). -/
theorem sizePreserved (comm : F → Prop) (E : Pbes F P n) : SizePreserved comm E := sorry

section Semantics

variable {D : Type} [Inhabited D] (I : F → List D → D) (T : D → Prop)

/-- **Automorphisms act as their restriction (Lemma 3).** If every symbol in `comm` is
interpreted by a commutative binary function, `E` is well-formed, `h` is an automorphism of the
directed SDG of `E` and `π = h|pars(E)`, then `h` maps every subformula and parameter `φ` to a
formula `ψ` that has the same value as `π(φ)` and holds in the same environments. See
`AgreesWithAct` (`Theory/Pbes/SymmetryDetection.lean`). -/
theorem agreesWithAct (comm : F → Prop) (E : Pbes F P n) : AgreesWithAct I T comm E := sorry

/-- **SDG automorphisms give symmetries (Theorem 2).** If every symbol in `comm` is interpreted
by a commutative binary function, `E` is well-formed, `h` is an automorphism of the directed SDG
of `E` with role-coloured update arcs, and `π = h|pars(E)`, then `π` is a symmetry of `E`:
`π(φ_X) ≡ φ_X` for every equation. See `SymmetryFromAutomorphism`
(`Theory/Pbes/SymmetryDetection.lean`). -/
theorem symmetryFromAutomorphism (comm : F → Prop) (E : Pbes F P n) :
    SymmetryFromAutomorphism I T comm E := sorry

end Semantics

/-! ## The paper's SDG -/

/-- **The undirected SDG is unsound.** There is a well-formed PBES with three Boolean parameters
and an automorphism of its undirected SDG whose restriction to the parameters is not a symmetry.
See `UndirectedUnsound` (`Theory/Pbes/SymmetryDetection.lean`). -/
theorem undirectedUnsound : UndirectedUnsound := sorry

/-- **Uncoloured update arcs are unsound.** There is a well-formed PBES with three Boolean
parameters and an automorphism of its directed SDG, with the paper's uncoloured update arcs,
whose restriction to the parameters is not a symmetry. See `UncolouredUpdatesUnsound`
(`Theory/Pbes/SymmetryDetection.lean`). -/
theorem uncolouredUpdatesUnsound : UncolouredUpdatesUnsound := sorry

end MercLib.Symmetry

namespace MercLib.Evidence

variable {A : Type*}

/-! ## Evidence generation (Section 3 of [Stramaglia2025]) -/

/-- **The core preserves the solution (Lemma 1).** If the evidence equations of `B` are
`Z⁺ = true` and `Z⁻ = false`, then every instantiation `a` other than an evidence variable holds
in `B` iff it holds in `core(B)`. See `CorePreserves` (`Theory/Pbes/Evidence.lean`). -/
theorem corePreserves (B : Bes A) : CorePreserves B := sorry

/-- **Removing the counterexample information preserves the solution (Lemma 2).** If the
evidence equations of `B` are `Z⁺ = true` and `Z⁻ = false`, then every instantiation `a` other
than an evidence variable holds in `core(B)` iff it holds in `true(B)`. See `TruePreserves`
(`Theory/Pbes/Evidence.lean`). -/
theorem truePreserves (B : Bes A) : TruePreserves B := sorry

/-- **Proof graphs of the core extend (Proposition 1).** If the evidence equations of `B` are
`Z⁺ = true` and `Z⁻ = false` and `G` is a proof graph of `core(B)`, then there is a proof graph of
`combine(true(B), G)` that contains the vertices of `G` and the edges of `G` between
instantiations other than evidence variables. See `CombineExtends`
(`Theory/Pbes/Evidence.lean`). -/
theorem combineExtends (B : Bes A) : CombineExtends B := sorry

/-- **Proof graphs of the core extend, for merc's guided PBES.** As `combineExtends`, for
`guided(true(B), G)`. See `GuidedExtends` (`Theory/Pbes/Evidence.lean`). -/
theorem guidedExtends (B : Bes A) : GuidedExtends B := sorry

/-- **Theorem 2 fails as stated.** For `µX = X`, the empty graph `G` is a proof graph of the
core, and the graph with the single vertex `X` is a proof graph of `combine(true(E), G)` but not of
`E`. See `CombineUnsound` (`Theory/Pbes/Evidence.lean`). -/
theorem combineUnsound : CombineUnsound := sorry

/-- **Proof graphs of the combined PBES are proof graphs (Theorem 2, restricted).** If the
evidence equations of `B` are `Z⁺ = true` and `Z⁻ = false`, then every proof graph of
`combine(true(B), G)` whose vertices other than evidence variables are vertices of `G` is a proof
graph of `B`. See `CombineSound` (`Theory/Pbes/Evidence.lean`). -/
theorem combineSound (B : Bes A) : CombineSound B := sorry

/-- **Proof graphs of the guided PBES are proof graphs (Theorem 2, for merc).** For every graph
`G`, every proof graph of `guided(true(B), G)` is a proof graph of `B`. See `GuidedSound`
(`Theory/Pbes/Evidence.lean`). -/
theorem guidedSound (B : Bes A) : GuidedSound B := sorry

/-- **Proof graphs and refutation graphs are consistent.** No instantiation is a vertex of both
a proof graph and a refutation graph of `B`. See `Consistent` (`Theory/Pbes/Evidence.lean`). -/
theorem consistent (B : Bes A) : Consistent B := sorry

/-- **Two-phase evidence generation is correct.** If `S` returns a proof graph or a refutation
graph containing the instantiation for every equation system, and the evidence equations of `B`
are `Z⁺ = true` and `Z⁻ = false`, then the evidence that `solveWithEvidence S B a` returns
contains `a`, and is a proof graph of `B` if `a` holds and a refutation graph of `B` otherwise.
See `SolveWithEvidenceCorrect` (`Algorithms/Pbes/Evidence.lean`). -/
theorem solveWithEvidenceCorrect (S : Solver A) (B : Bes A) (a : A) :
    SolveWithEvidenceCorrect S B a := sorry

/-- **The two phases agree.** Under the hypotheses of `solveWithEvidenceCorrect`, if `a` is not
an evidence variable then `solveWithEvidence S B a` returns evidence. See
`SolveWithEvidenceSucceeds` (`Algorithms/Pbes/Evidence.lean`). -/
theorem solveWithEvidenceSucceeds (S : Solver A) (B : Bes A) (a : A) :
    SolveWithEvidenceSucceeds S B a := sorry

end MercLib.Evidence
