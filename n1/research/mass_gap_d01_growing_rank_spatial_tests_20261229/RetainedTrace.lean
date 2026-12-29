import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Spatial
set_option maxHeartbeats 1000000

open Finset MeasureTheory
variable {ι κ Ω : Type*}

/-- One retained assignment into two complete-line factors. The
coordinate sets are independent, even on overlapping spatial supports. -/
theorem assigned_sum (I : Finset ι) (J : Finset κ)
    (p u : ι → ℝ) (q v : κ → ℝ) (w : ι → κ → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ j ∈ J, 0 ≤ q j)
    (sub : ∀ i ∈ I, ∀ j ∈ J, w i j ≤ u i * v j) :
    (∑ i ∈ I, ∑ j ∈ J, w i j * (p i * q j)) ≤
      (∑ i ∈ I, u i * p i) * ∑ j ∈ J, v j * q j := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_mul_mul_comm (u i) (p i)]
  exact mul_le_mul_of_nonneg_right (sub i hi j hj) (mul_nonneg (hp i hi) (hq j hj))

/-- Put the discrepancy in the first column of each partition. The
sum of products is bounded by the product of sums on this same draw. -/
theorem group_assignments (s : Finset ι) (f g : ι → ℝ) (Z : ℝ)
    (fp : ∀ i ∈ s, 0 ≤ f i) (gp : ∀ i ∈ s, 0 ≤ g i)
    (parts : Z^2 ≤ ∑ i ∈ s, f i * g i) :
    Z^2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i := by
  rw [sum_mul]
  exact parts.trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (single_le_sum gp hi) (fp i hi))

/-- Continuous original measure. No finiteness assumption on its
total unmarked mass and no division by a pointwise vacuum. -/
theorem one_bracket [MeasurableSpace Ω] (μ : Measure Ω)
    (Z F G : Ω → ℝ) (B δ : ℝ) (dp : 0 < δ)
    (zi : Integrable Z μ) (fi : Integrable F μ) (gi : Integrable G μ)
    (fp : ∀ x, 0 ≤ F x) (gp : ∀ x, 0 ≤ G x)
    (sq : ∀ x, Z x ^ 2 ≤ F x * G x)
    (small : (∫ x, F x ∂μ) ≤ δ^2 * B)
    (base : (∫ x, G x ∂μ) ≤ B) :
    (∫ x, Z x ∂μ) ≤ δ * B := by
  have am : ∀ x, 2*δ*Z x ≤ F x + δ^2 * G x := by
    intro x
    have hn : 0 ≤ F x + δ^2 * G x :=
      add_nonneg (fp x) (mul_nonneg (sq_nonneg _) (gp x))
    by_contra! h
    have hs := pow_lt_pow_left₀ h hn (by decide : (2:ℕ) ≠ 0)
    linarith only [hs,mul_le_mul_of_nonneg_left (sq x) (sq_nonneg δ),
      sq_nonneg (F x - δ^2*G x)]
  have h := integral_mono (zi.const_mul (2*δ))
    (fi.add (gi.const_mul (δ^2))) am
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add fi (gi.const_mul _),integral_const_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ by positivity)
  linarith only [h,small,mul_le_mul_of_nonneg_left base (sq_nonneg δ)]

#print axioms Overlap.Spatial.assigned_sum
#print axioms Overlap.Spatial.group_assignments
#print axioms Overlap.Spatial.one_bracket

end Overlap.Spatial
