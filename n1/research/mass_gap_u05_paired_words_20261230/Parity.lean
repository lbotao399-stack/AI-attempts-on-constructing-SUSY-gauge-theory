import TwistedVacuum.TwoSides
import TwistedVacuum.Algebra

/-! A parity phase for an ordered list, including the empty list. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology TwistedVacuum
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def oddList {I : Type} : List I → Bool
  | [] => false
  | _ :: w => !oddList w

def eta (q : Bool) : ℂ := if q then Complex.I else 1

def power (Q : Type) [Fintype Q] [DecidableEq Q] (q : Bool) : Carrier Q :=
  if q then klein Q else 1

theorem add_power (q : Bool) : klein Q * power Q q = power Q (!q) := by
  cases q <;> simp [power,klein_unit]

omit [DecidableEq Q] in
theorem sign_conj (r : State Q) : conj (totalSign r) = totalSign r := by
  simp [totalSign,signBit,apply_ite]

def component (r : State Q) (q : Bool) : ℂ := if q then totalSign r else 1

omit [DecidableEq Q] in
theorem component_conj (r : State Q) (q : Bool) :
    conj (component r q) = component r q := by
  cases q <;> simp [component,sign_conj]

theorem power_row (r s : State Q) (q : Bool) (X : Carrier Q) :
    (power Q q * X) r s = component r q * X r s := by
  cases q <;> simp [power,component,klein,Matrix.diagonal_mul]

#print axioms PairedWords.oddList
#print axioms PairedWords.eta
#print axioms PairedWords.power
#print axioms PairedWords.add_power
#print axioms PairedWords.sign_conj
#print axioms PairedWords.component
#print axioms PairedWords.component_conj
#print axioms PairedWords.power_row

end PairedWords
end
