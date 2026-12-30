import TwistedVacuum.Occupation

/-! Parity supplies the sign between the two copies of the fermion algebra. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def totalSign (r : State Q) : ℂ := ∏ i, signBit (r i)

def klein (Q : Type) [Fintype Q] [DecidableEq Q] : Mat (State Q) := Matrix.diagonal totalSign

omit [DecidableEq Q] in
theorem total_unit (r : State Q) : totalSign r * totalSign r = 1 := by
  rw [totalSign,← Finset.prod_mul_distrib]
  simp [sign_inv]

theorem total_flip (i : Q) (r : State Q) : totalSign (toggle i r) = -totalSign r := by
  unfold totalSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => signBit (r j)) (Finset.mem_univ i),
    toggle_same,sign_flip,neg_mul]
  congr 2
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [toggle_other (Finset.mem_erase.mp hj).1]

theorem klein_unit : klein Q * klein Q = 1 := by
  ext r s
  by_cases h : r = s <;>
    simp [klein,Matrix.diagonal_mul,Matrix.diagonal_apply,h,Matrix.one_apply,total_unit]

theorem klein_odd (p : Bool) (i : Q) : klein Q * act p i = -(act p i * klein Q) := by
  ext r s
  simp only [klein,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.neg_apply,act]
  by_cases h : s = toggle i r
  · subst s
    simp [total_flip,mul_comm]
  · simp [h]

#print axioms TwistedVacuum.totalSign
#print axioms TwistedVacuum.klein
#print axioms TwistedVacuum.total_unit
#print axioms TwistedVacuum.total_flip
#print axioms TwistedVacuum.klein_unit
#print axioms TwistedVacuum.klein_odd

end TwistedVacuum
end
