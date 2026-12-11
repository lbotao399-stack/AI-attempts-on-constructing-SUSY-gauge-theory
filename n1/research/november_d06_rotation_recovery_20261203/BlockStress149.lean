import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace D06BlockStress149

/-- The extra low-block-energy factor uses Cauchy on *both*
conditional projection legs. This is finite norm bookkeeping. -/
theorem guarded_cs {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (d B : ℝ) (hd : 0 ≤ d)
    (hu : (∑ i ∈ s, u i ^ 2) ≤ d)
    (hv : (∑ i ∈ s, v i ^ 2) ≤ B) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ d * B := by
  have hV : 0 ≤ ∑ i ∈ s, v i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  calc
    _ ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s u v
    _ ≤ d * (∑ i ∈ s, v i ^ 2) := mul_le_mul_of_nonneg_right hu hV
    _ ≤ d * B := mul_le_mul_of_nonneg_left hv hd

/-- Additional upper bound on the low-energy weighted theta marginal. -/
theorem temporal_weight (theta W : ℝ) (ht : 0 < theta) :
    theta ^ 2 * min theta (W ^ 2 / theta) ≤ W ^ 2 * theta := by
  calc
    _ ≤ theta ^ 2 * (W ^ 2 / theta) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg theta)
    _ = W ^ 2 * theta := by field_simp

/-- Exact scalar shift of the complementary filter for degree one (general
degree is polynomial divisibility of any p with p(1)=1). -/
theorem div_guard (u a : ℚ) :
    1 - (a*u + 1-a)^2 = (1-u)*(a*(a*u+2-a)) := by ring

theorem price_joint :
    6*(3/10:ℚ) + 1/16 + 2*(1/128:ℚ) - 2 < 0 := by norm_num
theorem price_fixed :
    6*(3/5:ℚ) + 1/16 + 2*(1/128:ℚ) - 4 < 0 := by norm_num

/-- Estimate mixed terms only inside the common positive seminorm.
No smallness of the unfiltered cross covariance. -/
theorem guarded_split (y i p cross f : ℝ)
    (h : f*y = i^2 + 2*cross + p^2) (hm : cross ≤ i*p) :
    f*y ≤ 2*i^2 + 2*p^2 := by nlinarith [sq_nonneg (i-p)]

theorem slab_joint :
    3*(3/5:ℚ) + 1/16 + 2*(1/128:ℚ) - 2 < 0 := by norm_num
theorem slab_fixed :
    3*(9/10:ℚ) + 1/16 + 2*(1/128:ℚ) - 4 < 0 := by norm_num

#print axioms slab_joint
#print axioms slab_fixed
#print axioms guarded_cs
#print axioms temporal_weight
#print axioms div_guard
#print axioms price_joint
#print axioms price_fixed
#print axioms guarded_split
end D06BlockStress149
