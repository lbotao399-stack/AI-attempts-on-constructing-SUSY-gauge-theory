import TwistedVacuum.Ket
import TwistedVacuum.Sandwich

/-! Finite occupation strings and single changes of occupation. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

abbrev State (Q : Type) := Q → Bool

def toggle (i : Q) (r : State Q) : State Q := Function.update r i (!(r i))

omit [Fintype Q] in
theorem toggle_same (i : Q) (r : State Q) : toggle i r i = !(r i) := by
  simp [toggle]

omit [Fintype Q] in
theorem toggle_other {i j : Q} (h : j ≠ i) (r : State Q) : toggle i r j = r j := by
  simp [toggle,h]

omit [Fintype Q] in
theorem toggle_twice (i : Q) (r : State Q) : toggle i (toggle i r) = r := by
  funext j
  by_cases h : j = i
  · subst j
    rw [toggle_same,toggle_same,Bool.not_not]
  · rw [toggle_other h,toggle_other h]

omit [Fintype Q] in
theorem toggle_commute {i j : Q} (h : i ≠ j) (r : State Q) :
    toggle i (toggle j r) = toggle j (toggle i r) := by
  funext k
  by_cases h₁ : k = i
  · subst k
    rw [toggle_same,toggle_other h,toggle_other h,toggle_same]
  by_cases h₂ : k = j
  · subst k
    rw [toggle_other h.symm,toggle_same,toggle_same,toggle_other h.symm]
  rw [toggle_other h₁,toggle_other h₂,toggle_other h₂,toggle_other h₁]

def label (i : Q) : ℕ := (Fintype.equivFin Q i).val

omit [DecidableEq Q] in
theorem label_inj {i j : Q} (h : label i = label j) : i = j :=
  (Fintype.equivFin Q).injective (Fin.ext h)

def signBit (b : Bool) : ℂ := if b then -1 else 1

theorem sign_flip (b : Bool) : signBit (!b) = -signBit b := by cases b <;> simp [signBit]

theorem sign_inv (b : Bool) : signBit b * signBit b = 1 := by cases b <;> simp [signBit]

def factors (i : Q) (r : State Q) (j : Q) : ℂ :=
  if label j < label i then signBit (r j) else 1

def stringSign (i : Q) (r : State Q) := ∏ j, factors i r j

#print axioms TwistedVacuum.State
#print axioms TwistedVacuum.toggle
#print axioms TwistedVacuum.toggle_same
#print axioms TwistedVacuum.toggle_other
#print axioms TwistedVacuum.toggle_twice
#print axioms TwistedVacuum.toggle_commute
#print axioms TwistedVacuum.label
#print axioms TwistedVacuum.label_inj
#print axioms TwistedVacuum.signBit
#print axioms TwistedVacuum.sign_flip
#print axioms TwistedVacuum.sign_inv
#print axioms TwistedVacuum.factors
#print axioms TwistedVacuum.stringSign

end TwistedVacuum
end
