import TwistedVacuum.Products

/-! The corner matrix defines the correctly occupied bra and ket on the two sides. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem vacuum_corner (r : State Q) : projectorAt r r r = 1 := by simp [projectorAt]

theorem killer_left (r : State Q) {p : Bool} {i : Q} (h : p = r i) :
    act p i * projectorAt r = 0 := by
  ext s t
  simp [Matrix.mul_apply,projectorAt,mul_ite,Finset.sum_ite_eq',act_right r h]

theorem killer_right (r : State Q) {p : Bool} {i : Q} (h : p ≠ r i) :
    projectorAt r * act p i = 0 := by
  ext s t
  by_cases e : s = r <;>
    simp [Matrix.mul_apply,projectorAt,e,ite_mul,Finset.sum_ite_eq',act_left r h]

theorem side_empty (r : State Q) (p : Bool) (j : Bool × Q) (h : p = splitOcc r j) :
    sideAct p j (projectorAt r) = 0 := by
  rcases j with ⟨b,i⟩
  cases b
  · change first p i _ = _
    rw [first_apply,Matrix.mul_assoc,killer_left r (show p = r i from h),mul_zero,smul_zero]
  · have e : p ≠ r i := by
      change p = (!r i) at h
      simp [h]
    change secondSide p i _ = _
    rw [second_apply,Matrix.mul_assoc,killer_right r e,mul_zero,smul_zero]

theorem side_bra (r : State Q) (p : Bool) (j : Bool × Q) (h : p ≠ splitOcc r j)
    (X : Carrier Q) : sideAct p j X r r = 0 := by
  rcases j with ⟨b,i⟩
  cases b
  · change first p i X r r = _
    rw [first_apply,Matrix.mul_assoc,Matrix.smul_apply,klein,Matrix.diagonal_mul]
    simp [Matrix.mul_apply,act_left r (show p ≠ r i from h)]
  · have e : p = r i := by
      change p ≠ (!r i) at h
      cases p <;> cases v : r i <;> simp_all
    change secondSide p i X r r = _
    rw [second_apply,Matrix.mul_assoc,Matrix.smul_apply,klein,Matrix.diagonal_mul]
    simp [Matrix.mul_apply,act_right r e]

#print axioms TwistedVacuum.vacuum_corner
#print axioms TwistedVacuum.killer_left
#print axioms TwistedVacuum.killer_right
#print axioms TwistedVacuum.side_empty
#print axioms TwistedVacuum.side_bra

end TwistedVacuum
end
