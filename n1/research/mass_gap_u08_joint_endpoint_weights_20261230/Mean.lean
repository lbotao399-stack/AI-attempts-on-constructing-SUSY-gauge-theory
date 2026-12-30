import Endpoint.Divided
import ExteriorRead.Event

/-! Integrate the squared, divided cell sum before passing to any mean on a selected event. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m d R W C : ℝ} {n o z : Ω → ℝ}

theorem mean_price (hn : Integrable n μ) (ho : Integrable o μ) (hm : 0 < m)
    (hp : ∀ᵐ x ∂μ, 0 < n x)
    (hz : AEStronglyMeasurable (fun x => z x ^ 2 / n x) μ)
    (h : ∀ᵐ x ∂μ, m * (z x^2/n x) ≤ 2*W^2 * (m*n x + 2*d*R^2*o x)) :
    Integrable (fun x => z x^2 / n x) μ ∧
    m * (∫ x, z x^2 / n x ∂μ) ≤
      2*W^2 * (m*(∫ x, n x ∂μ) + 2*d*R^2*(∫ x, o x ∂μ)) := by
  have a := hn.const_mul m
  have b := ho.const_mul (2*d*R^2)
  have j := (a.add b).const_mul (2*W^2)
  dsimp only [Pi.add_apply] at j
  have e : Integrable (fun x => m * (z x^2 / n x)) μ := by
    refine j.mono' (aestronglyMeasurable_const.mul hz) ?_
    filter_upwards [hp,h] with x r t
    rw [Real.norm_of_nonneg (mul_nonneg hm.le (div_nonneg (sq_nonneg _) r.le))]
    exact t
  have t := integral_mono_ae e j h
  rw [integral_const_mul,integral_const_mul,integral_add a b,
    integral_const_mul,integral_const_mul] at t
  refine ⟨?_,t⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul] using e.const_mul m⁻¹

theorem to_physical {o n z q : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hd : 0 ≤ d) (hn : n ≤ C) (hc : 0 ≤ C)
    (ho : o ≤ C * (m/q)) (hr' : R^2 ≤ q * W) {A : ℝ}
    (h : m*z ≤ 2*A^2 * (m*n + 2*d*R^2*o)) :
    z ≤ 2*A^2 * (C + 2*d*W*C) := by
  have t : R^2 * o ≤ W * C * m := by
    calc
      _ ≤ R^2 * (C * (m/q)) := mul_le_mul_of_nonneg_left ho (sq_nonneg _)
      _ ≤ q * W * (C * (m/q)) := mul_le_mul_of_nonneg_right hr' (by positivity)
      _ = W * C * m := by field_simp; ring
  apply le_of_mul_le_mul_left _ hm
  refine h.trans ?_
  rw [mul_left_comm m]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hn hm.le,mul_le_mul_of_nonneg_left t hd]

#print axioms Endpoint.mean_price
#print axioms Endpoint.to_physical

end Endpoint
end
