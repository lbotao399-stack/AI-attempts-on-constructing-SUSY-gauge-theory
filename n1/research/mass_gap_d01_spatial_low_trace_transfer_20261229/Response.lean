import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Trace
set_option maxHeartbeats 1000000

open Finset

variable {ι : Type*}

/-- At a given omitted line the visible part of the marked measurement
need only dominate the excess over the norm of the perturbation. -/
theorem observed_slot (a δ D b C Q : ℝ)
    (nn : 0 ≤ a) (dp : 0 ≤ D) (cp : 0 ≤ C)
    (cost : D ≤ C*b) (obs : b * (max (a-δ) 0)^2 ≤ Q) :
    D * a^2 ≤ 2*C*Q + 2*D*δ^2 := by
  let v := max (a-δ) 0
  have av : a ≤ v + δ := by
    have t : a-δ ≤ v := le_max_left _ _
    linarith
  have a2 : a^2 ≤ 2*v^2 + 2*δ^2 := by
    linarith [pow_le_pow_left₀ nn av 2, sq_nonneg (v-δ)]
  have h : D * v^2 ≤ C*Q :=
    (mul_le_mul_of_nonneg_right cost (sq_nonneg _)).trans
      ((mul_assoc C b (v^2)).le.trans (mul_le_mul_of_nonneg_left obs cp))
  linarith only [h,mul_le_mul_of_nonneg_left a2 dp]

/-- A single positive trace pays for measurements in all omitted
directions before choosing the sharp height of the external row. -/
theorem observed_frame (s : Finset ι) (a b : ι → ℝ) (δ D C Q : ℝ)
    (nn : ∀ i ∈ s, 0 ≤ a i) (dp : 0 ≤ D) (cp : 0 ≤ C)
    (cost : ∀ i ∈ s, D ≤ C*b i)
    (obs : ∀ i ∈ s, b i * (max (a i-δ) 0)^2 ≤ Q) :
    D * (∑ i ∈ s, a i^2) ≤ (s.card:ℝ) * (2*C*Q + 2*D*δ^2) := by
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ s, (2*C*Q + 2*D*δ^2) := sum_le_sum fun i hi =>
      observed_slot _ _ _ _ _ _ (nn i hi) dp cp (cost i hi) (obs i hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- The inverse of the next-to-last observed pair is absorbed by
omitting just that pair. The largest of the two possible costs suffices. -/
theorem second_price (z s : ℝ) (zp : 0 ≤ z) (sp : 0 < s) :
    z * s^2 * (max 1 s⁻¹)^2 = max (z*s^2) z := by
  by_cases h : 1 ≤ s
  · rw [max_eq_left ((inv_le_one₀ sp).mpr h),one_pow,mul_one,max_eq_left]
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2) zp]
  have hs := le_of_not_ge h
  rw [max_eq_right ((one_le_inv₀ sp).mpr hs),mul_assoc z,← mul_pow,mul_inv_cancel₀ sp.ne',one_pow,mul_one,max_eq_right]
  nlinarith [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ sp.le hs 2) zp]

/-- The two paired exterior products in the top estimate have exactly
the four powers needed by the two complete measurements. -/
theorem response_product (M R D S F f : ℝ) (rp : 0 ≤ R) (dp : 0 ≤ D)
    (sp : 0 ≤ S) (fp : 0 ≤ F) :
    (M * Real.sqrt (D*R) * Real.sqrt (S*F) * f)^2 =
      (M*R*S) * (M*D*F*f^2) := by
  simp only [mul_pow, Real.sq_sqrt (mul_nonneg dp rp),Real.sq_sqrt (mul_nonneg sp fp)]
  ring

#print axioms Overlap.Trace.observed_slot
#print axioms Overlap.Trace.observed_frame
#print axioms Overlap.Trace.second_price
#print axioms Overlap.Trace.response_product

end Overlap.Trace
