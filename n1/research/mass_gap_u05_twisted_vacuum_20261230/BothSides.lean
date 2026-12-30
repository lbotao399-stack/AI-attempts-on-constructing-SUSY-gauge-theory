import TwistedVacuum.Relations
import TwistedVacuum.Pure

/-! The product of two filled configurations realizes the physical vacuum on the two halves. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem two_filled (r : State Q) : Filled (twoSides r) (splitOcc r) := by
  constructor
  · exact vacuum_corner r
  · exact sides_car r
  · rintro ⟨p,j⟩ h T
    rw [sides_letter]
    exact side_bra r p j h (T (projectorAt r))
  · rintro ⟨p,j⟩ h T
    rw [sides_letter]
    change T (sideAct p j (projectorAt r)) r r = 0
    rw [side_empty r p j h,map_zero,Matrix.zero_apply]

omit [DecidableEq Q] in
theorem projector_star' (r : State Q) : (projectorAt r)ᴴ = projectorAt r := by
  ext i j
  simp only [Matrix.conjTranspose_apply,projectorAt]
  split_ifs <;> simp_all

theorem projector_square (r : State Q) : projectorAt r * projectorAt r = projectorAt r := by
  ext i j
  by_cases h : i = r <;>
    simp [Matrix.mul_apply,projectorAt,h,ite_mul,Finset.sum_ite_eq']

#print axioms TwistedVacuum.two_filled
#print axioms TwistedVacuum.projector_star'
#print axioms TwistedVacuum.projector_square

end TwistedVacuum
end
