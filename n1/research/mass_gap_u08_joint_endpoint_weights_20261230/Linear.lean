import Endpoint.Residual
import Endpoint.Contact

/-! Integrate the two-free remainder using only first moments after the contact weight. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m d R W C : ℝ} {n o z : Ω → ℝ}
variable {g : Ω → ℝ} {A q : ℝ}

theorem linear_mean (hm : 0 < m) (hq : 0 < q)
    (hd : 0 ≤ d) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hp : ∀ᵐ x ∂μ, 0 ≤ g x*z x)
    (hn : Integrable (fun x => g x*n x) μ) (ho : Integrable (fun x => g x*o x) μ)
    (hz : AEStronglyMeasurable (fun x => g x*z x) μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ g x ∧ z x ≤ A * (n x + 2*d*R^2*o x/m))
    (h₀ : (∫ x, g x*n x ∂μ) ≤ C) (h₁ : (∫ x, g x*o x ∂μ) ≤ C*(m/q))
    (hr : R^2 ≤ q*W) :
    Integrable (fun x => g x*z x) μ ∧
    (∫ x, g x*z x ∂μ) ≤ A * (C + 2*d*W*C) := by
  have w := weighted_scalar (d:=d) (R:=R) (W:=A) hn ho hm hp hz (by
    filter_upwards [h] with x j
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left j.2 j.1) hm.le).trans_eq ?_
    field_simp
    ring)
  refine ⟨w.1,?_⟩
  apply le_of_mul_le_mul_left _ hm
  refine w.2.trans ?_
  rw [mul_left_comm m]
  refine mul_le_mul_of_nonneg_left ?_ ha
  have t : R^2 * (∫ x, g x*o x ∂μ) ≤ W*C*m := by
    calc
      _ ≤ R^2 * (C * (m/q)) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ ≤ q * W * (C * (m/q)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = W * C * m := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left h₀ hm.le,mul_le_mul_of_nonneg_left t hd]

#print axioms Endpoint.linear_mean

end Endpoint
end
