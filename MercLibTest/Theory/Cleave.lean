import MercLib.Theory.Cleave.Basic

/-!
# Tests for `MercLib.Theory.Cleave`

The machine of Example 2.7 of Laveaux and Willemse (ICE 2021), which alternates between two modes
with a counter `n` and a mode `s`, and its decomposition of Example 4.5 into `Machine_V(n)` and
`Machine_W(s)`. Example 4.7 argues that the two separation tuples are a cleave; here that is checked
(`machineCleave`) and Theorem 4.8 then gives the bisimilarity with the composition.
-/

namespace MercLibTest.Cleave

open Cslib
open MercLib.Cleave

/-- The parameters of the machine: the counter `n` and the mode `s`. -/
inductive Param
  | n
  | s
  deriving DecidableEq

/-- The sorts of the parameters. -/
abbrev Sort' : Param → Type
  | .n => ℕ
  | .s => Bool

/-- The summands of the machine. -/
inductive Summand
  | count
  | toggle
  deriving DecidableEq

/-- The actions of the machine. -/
inductive Action
  | count
  | toggle

/-- `Machine(n : Nat, s : Bool) = (n > 0) → count . Machine(n − 1, s)
  + (n ≈ 0) → toggle . Machine(if(¬s, 3, 1), ¬s)` (Example 2.7). -/
def machine : Lpe Param Summand Sort' (fun _ => Unit) Action where
  cond
    | .count, d, _ => d .n > 0
    | .toggle, d, _ => d .n = 0
  act
    | .count, _, _ => {.count}
    | .toggle, _, _ => {.toggle}
  next
    | .count, d, _ => fun
      | .n => (d .n - 1 : ℕ)
      | .s => (d .s : Bool)
    | .toggle, d, _ => fun
      | .n => (if !d .s then 3 else 1 : ℕ)
      | .s => (!d .s : Bool)

/-- The separation tuple `({n}, {count}, {count, toggle}, {(n ≈ 0)_toggle}, {τ_toggle},
{⟨s⟩_toggle})` of Example 4.5, which induces `Machine_V`. -/
def machineV : SeparationTuple machine Bool where
  U := {.n}
  K := {.count}
  J := Set.univ
  cond _ d _ := d .n = 0
  act _ _ _ := 0
  sync _ d _ := d .s
  K_subset_J := Set.subset_univ _
  independent i hi d d' e h := by
    obtain rfl : i = .count := hi
    have hn : d .n = d' .n := h .n rfl
    refine ⟨by simp [machine, hn], rfl, ?_⟩
    intro j hj
    obtain rfl : j = .n := hj
    simp [machine, hn]

/-- The separation tuple `({s}, ∅, {toggle}, {true_toggle}, {toggle_toggle}, {⟨s⟩_toggle})` of
Example 4.5, which induces `Machine_W`. -/
def machineW : SeparationTuple machine Bool where
  U := {.s}
  K := ∅
  J := {.toggle}
  cond _ _ _ := True
  act _ _ _ := {.toggle}
  sync _ d _ := d .s
  K_subset_J := Set.empty_subset _
  independent _ h := h.elim

private theorem toggle_of_mem {r : Summand} (hr : r ∈ machineV.J ∩ machineW.J) : r = .toggle :=
  hr.2

/-- The two separation tuples of Example 4.5 are a cleave (Example 4.7). -/
theorem machineCleave : IsCleave machine machineV machineW where
  syn := by
    constructor
    · ext r
      cases r <;> simp [machineV, machineW]
    · ext r
      cases r <;> simp [machineV, machineW]
  ind := by
    refine ⟨?_, fun _ h => h.elim⟩
    intro r hr d e _ j hj
    obtain rfl : r = .count := hr
    obtain rfl : j = .s := hj
    rfl
  ori := by
    intro r hr d e hc
    obtain rfl := toggle_of_mem hr
    exact ⟨hc, trivial, rfl, by simp [machineV, machineW, machine]⟩
  com := by
    intro r hr d e d' e' hc _ hs
    obtain rfl := toggle_of_mem hr
    refine ⟨fun | .n => d .n | .s => d' .s, (), ?_, ?_, hc, by simp [machineV, machineW, machine],
      ?_, ?_⟩
    · intro j hj
      obtain rfl : j = .n := hj
      rfl
    · intro j hj
      obtain rfl : j = .s := hj
      rfl
    · intro j hj
      obtain rfl : j = .n := hj
      have : d .s = d' .s := hs
      simp [machine, this]
    · intro j hj
      obtain rfl : j = .s := hj
      rfl

/-- The two components together have all parameters. -/
theorem machineCover : machineV.U ∪ machineW.U = Set.univ := by
  ext j
  cases j <;> simp [machineV, machineW]

/-- Theorem 4.8 for the machine: every state is bisimilar to its decomposition. -/
example (ι : (j : Param) → Sort' j) :
    LTS.Bisimilarity (relabel machine.lts (Multiset.map .act))
      (composition machine (fun a => a) machineV machineW) ι
      (proj machineV.U ι, proj machineW.U ι) :=
  cleaveValid machine (fun a => a) machineV machineW machineCover machineCleave ι

/-- Leaving out the synchronisation of `s` does not give a cleave (Example 4.7): when the two
components disagree on `s`, no state of the machine updates the counter as `Machine_V` does. -/
example : ¬ IsCleave machine { machineV with sync := fun _ _ _ => false }
    { machineW with sync := fun _ _ _ => false } := by
  intro h
  let d : (j : Param) → Sort' j := fun | .n => (0 : ℕ) | .s => false
  let d' : (j : Param) → Sort' j := fun | .n => (0 : ℕ) | .s => true
  obtain ⟨dρ, eρ, _, hW, _, _, hnV, _⟩ :=
    h.com .toggle ⟨trivial, rfl⟩ d () d' () rfl trivial rfl
  have hs : dρ .s = true := hW .s rfl
  have := hnV .n rfl
  simp [machine, d, hs] at this

end MercLibTest.Cleave
