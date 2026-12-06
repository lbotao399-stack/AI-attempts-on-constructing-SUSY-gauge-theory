import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
namespace ScalarSparseElimination
theorem matching_step {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (δ B : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, t i ≤ B)
    (hrow : ∑ i ∈ s, w i ≤ δ) (hB : 0 ≤ B) :
    ∑ i ∈ s, w i * t i ≤ δ * B := by
  calc
    _ ≤ ∑ i ∈ s, w i * B := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (ht i hi) (hw i hi))
    _ = (∑ i ∈ s, w i) * B := by rw [Finset.sum_mul]
    _ ≤ δ * B := mul_le_mul_of_nonneg_right hrow hB
theorem relative_normalize (A B e η : ℝ) (hA : 0 < A)
    (hη : 0 ≤ η) (hη1 : η < 1) (hB : (1-η)*A ≤ B)
    (he : e ≤ η*A) : 2*e/B ≤ 2*η/(1-η) := by
  have hp : 0 < 1-η := by linarith
  have hb : 0 < B := lt_of_lt_of_le (mul_pos hp hA) hB
  apply (div_le_div_iff₀ hb hp).2
  have h1 := mul_le_mul_of_nonneg_right he hp.le
  have h2 := mul_le_mul_of_nonneg_left hB hη
  nlinarith
theorem normalized_split (x y A B : ℝ) (ha : A ≠ 0) (hb : B ≠ 0) :
    x/A-y/B=(x-y)/A+y*(B-A)/(A*B) := by
  field_simp [ha,hb]
  ring
theorem covariance_split (xy exy mx my ex ey : ℝ) :
    xy-ex*ey=(xy-exy)+(exy-mx*my)+(mx*my-ex*ey) := by ring
theorem product_replace (x y z w : ℝ) : x*y-z*w=(x-z)*y+z*(y-w) := by ring
end ScalarSparseElimination
#print axioms ScalarSparseElimination.matching_step
#print axioms ScalarSparseElimination.relative_normalize
#print axioms ScalarSparseElimination.normalized_split
#print axioms ScalarSparseElimination.covariance_split
#print axioms ScalarSparseElimination.product_replace
