module

public import MercLib.Theory.Rewriting.SetAutomatonPartition
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonEval_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonInv_Proofs

/-! Machine-generated; may be freely edited or regenerated (see AGENTS.md).

The headline theorems of the set automaton; the proofs are in `SetAutomatonEval_Proofs`, for every
admissible partition. The paper's partition is the instance `Depends`. -/

namespace MercLib.SetAutomaton

/-- **Correctness of the set automaton (Theorem 1).** -/
public theorem setAutomatonCorrect {F : Type} [DecidableEq F] (ar : F → ℕ) (Ls : Finset (Pat F))
    (L : State F → Position) : Correct ar Ls L := by
  intro hL hne hLs t hc hw
  rw [output_eq]
  exact correct_aux depR_admissible (admissible_iff.1 hL) hne hLs t hc hw

/-- **Every position is inspected exactly once (Corollary 4).** -/
public theorem setAutomatonInspectsOnce {F : Type} [DecidableEq F] (ar : F → ℕ)
    (Ls : Finset (Pat F)) (L : State F → Position) : InspectsOnce ar Ls L := by
  intro hL hne hLs t hc hw
  have e : {n | Node ar Ls L t n} = {n | NodeBy depR ar Ls L t n} := Set.ext fun _ => node_iff
  rw [e]
  exact inspectsOnce_aux depR_admissible (admissible_iff.1 hL) hne hLs t hc hw

/-- **The automaton has finitely many states (Corollary 2).** -/
public theorem setAutomatonFinite {F : Type} [DecidableEq F] [Finite F] (ar : F → ℕ)
    (Ls : Finset (Pat F)) (L : State F → Position) : FinitelyManyStates ar Ls L := by
  intro hL hLs
  have e : {s | Reachable ar Ls L s} = {s | ReachableBy depR ar Ls L s} :=
    Set.ext fun _ => reachable_iff
  rw [e]
  exact finite_aux depR_admissible (admissible_iff.1 hL) hLs

/-- **The theorems hold for every admissible partition.** -/
public theorem partitionTheorems {F : Type} [DecidableEq F]
    (R : Position → F → Goal F → Goal F → Prop) [∀ l f, DecidableRel (R l f)] (ar : F → ℕ)
    (Ls : Finset (Pat F)) : PartitionTheorems R ar Ls :=
  fun hR _ => ⟨correct_aux hR, inspectsOnce_aux hR, finite_aux hR⟩

/-- **Locally admissible labellings are admissible.** -/
public theorem admissibleOfLocal {F : Type} [DecidableEq F]
    (R : Position → F → Goal F → Goal F → Prop) [∀ l f, DecidableRel (R l f)] (ar : F → ℕ)
    (Ls : Finset (Pat F)) : AdmissibleOfLocal R ar Ls := by
  intro hR hne hLs L hloc
  have hI : ∀ s, ReachableBy R ar Ls L s → Inv Ls s := by
    intro s h
    induction h with
    | init =>
      obtain ⟨p, hp⟩ := hne
      exact ⟨ginv_initial hLs, ⟨_, Finset.mem_image.2 ⟨p, hp, rfl⟩, rfl⟩⟩
    | step _ hd ih =>
      obtain ⟨g, hg, rfl, -⟩ := mem_delta.1 hd
      obtain ⟨r, hr, hroot⟩ := ih.root
      have hl := label_mem (hloc _ ⟨r, hr, hroot, (ih.goals r hr).1⟩)
      obtain ⟨h1, h2⟩ := ginv_lift (hR.ok _ _) (ginv_deriv hLs ih.toGInv hl) hg
      exact ⟨h1, h2⟩
  intro s hs ⟨g, hg, hroot⟩
  exact hloc s ⟨g, hg, hroot, ((hI s hs).goals g hg).1⟩

/-- **merc's partition is admissible.** -/
public theorem mercPartitionAdmissible {F : Type} [DecidableEq F] (ar : F → ℕ)
    (Ls : Finset (Pat F)) : MercPartitionAdmissible ar Ls :=
  merc_admissible

end MercLib.SetAutomaton
