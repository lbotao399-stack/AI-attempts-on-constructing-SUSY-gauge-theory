import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite scalar parts of the cofacial proof. No claim that finite declarations
construct Wilson conditional measures or Schwinger functions. -/
namespace D06.CofacialReview122
theorem cofacialExponent (b j t : ℚ) (hb : 0 < b) (ht : t = j/(10*b)) :
    10*b*t^2 - 2*j*t = -j^2/(10*b) := by
  rw [ht]; field_simp [ne_of_gt hb]; ring

theorem faceCoshGuard : (1/2:ℚ)+(1/100)/(24*(1-1/100)) < 10/19 := by norm_num
theorem faceAngleGuard : (4:ℚ)*(16/100)/10 < 1/10 := by norm_num
theorem twoClockIncidence : (4*4+2+1:ℕ) = 19 := by norm_num

theorem jointSquareSpend (a b : ℚ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b)]

theorem coldCut {ι : Type*} (s : Finset ι) (v : ι → ℚ) (d : ℚ)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ d) :
    ∑ i ∈ s, (v i)^2 ≤ d * ∑ i ∈ s, v i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (hv i hi).2 (hv i hi).1

theorem positiveGainMargin : (8:ℚ)*(19/20)/10 > 3/4 := by norm_num
theorem squaredGainConversion (d : ℚ) :
    8 * ((3/4)*d^2) = 6*d^2 := by ring

#print axioms cofacialExponent
#print axioms faceCoshGuard
#print axioms faceAngleGuard
#print axioms twoClockIncidence
#print axioms jointSquareSpend
#print axioms coldCut
#print axioms positiveGainMargin
#print axioms squaredGainConversion
end D06.CofacialReview122
