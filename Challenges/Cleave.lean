import MercLib.Theory.Cleave.Cleave

/-!
# Comparator challenge: decomposing linear processes (human-vetted)

The headline theorems of `MercLib/Theory/Cleave/`, stated with `sorry` against the human-vetted
spec file only; `lake comparator` checks them against the solution module `MercLib` (see
`Challenges.Refinement`).

Every statement must be written exactly as in the proof files (binder names and binder kinds
included): the comparison is syntactic, not up to definitional unfolding.
-/

namespace MercLib.Cleave

/-- **Theorem 5.3 of [Laveaux2021b].** Let `tV` and `tW` be a cleave of the linear process `P` that
together cover all parameters of `P`, and let `ψ` be a state invariant of `P`. Strengthen the
conditions of the summands in `J_V ∩ J_W` of both components with `ψ`. Then every state `ι` of `P`
in which `ψ` holds is strongly bisimilar to the state `(ι|V, ι|W)` of the composition
`τ_{tag}(∇_A(τ_{sync}(Γ_C(P_V ‖ P_W))))` of the restricted components. See `InvariantCleaveValid`
(`Theory/Cleave/Cleave.lean`). -/
theorem invariantCleaveValid {N I : Type} {D : N → Type} {E : I → Type} {Act H Λ : Type}
    (P : Lpe N I D E Act) (lab : Act → Λ) (tV tW : SeparationTuple P H)
    (ψ : ((j : N) → D j) → Prop) : InvariantCleaveValid P lab tV tW ψ := sorry

/-- **Theorem 4.8 of [Laveaux2021b].** Let `tV` and `tW` be a cleave of the linear process `P`
(requirements SYN, IND, ORI and COM of Definition 4.6) that together cover all parameters of `P`.
Then every state `ι` of `P` is strongly bisimilar to the state `(ι|V, ι|W)` of the composition
`τ_{tag}(∇_A(τ_{sync}(Γ_C(P_V ‖ P_W))))` of the two components, so the cleave is a valid
decomposition. See `CleaveValid` (`Theory/Cleave/Cleave.lean`). -/
theorem cleaveValid {N I : Type} {D : N → Type} {E : I → Type} {Act H Λ : Type}
    (P : Lpe N I D E Act) (lab : Act → Λ) (tV tW : SeparationTuple P H) :
    CleaveValid P lab tV tW := sorry

/-- **A cleave must cover all parameters.** There is a linear process with one Boolean parameter
and a cleave of it whose components both leave out that parameter, such that a state of the
process is not bisimilar to the corresponding state of the composition: the assumption
`V ∪ W = univ` of `cleaveValid`, which the paper leaves implicit, cannot be dropped. See
`CleaveWithoutCoverUnsound` (`Theory/Cleave/Cleave.lean`). -/
theorem cleaveWithoutCoverUnsound : CleaveWithoutCoverUnsound := sorry

end MercLib.Cleave
