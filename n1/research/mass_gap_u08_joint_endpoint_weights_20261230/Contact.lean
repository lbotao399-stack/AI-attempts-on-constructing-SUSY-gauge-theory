import Endpoint.Transfer

/-! Add the squared contact before integration. The same weight multiplies the norm and the odd source. -/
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

theorem weighted_scalar (hn : Integrable n μ) (ho : Integrable o μ) (hm : 0 < m)
    (hp : ∀ᵐ x ∂μ, 0 ≤ z x)
    (hz : AEStronglyMeasurable z μ)
    (h : ∀ᵐ x ∂μ, m * (z x) ≤ W * (m*n x + 2*d*R^2*o x)) :
    Integrable z μ ∧
    m * (∫ x, z x ∂μ) ≤
      W * (m*(∫ x, n x ∂μ) + 2*d*R^2*(∫ x, o x ∂μ)) := by
  have a := hn.const_mul m
  have b := ho.const_mul (2*d*R^2)
  have j := (a.add b).const_mul (W)
  dsimp only [Pi.add_apply] at j
  have e : Integrable (fun x => m * (z x)) μ := by
    refine j.mono' (aestronglyMeasurable_const.mul hz) ?_
    filter_upwards [hp,h] with x r t
    rw [Real.norm_of_nonneg (mul_nonneg hm.le r)]
    exact t
  have t := integral_mono_ae e j h
  rw [integral_const_mul,integral_const_mul,integral_add a b,
    integral_const_mul,integral_const_mul] at t
  refine ⟨?_,t⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul] using e.const_mul m⁻¹

theorem contact (hm : 0 < m) (hq : 0 < q) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hp : ∀ᵐ x ∂μ, 0 < n x)
    (hn : Integrable (fun x => g x^2 * n x) μ)
    (ho : Integrable (fun x => g x^2 * o x) μ)
    (hz : AEStronglyMeasurable (fun x => (g x*z x)^2 / n x) μ)
    (h : ∀ᵐ x ∂μ, m * (z x^2/n x) ≤ 2*A^2 * (m*n x + 2*d*R^2*o x))
    (h₀ : (∫ x, g x^2*n x ∂μ) ≤ C) (h₁ : (∫ x, g x^2*o x ∂μ) ≤ C * (m/q))
    (hr : R^2 ≤ q*W) :
    Integrable (fun x => (g x*z x)^2 / n x) μ ∧
    (∫ x, (g x*z x)^2 / n x ∂μ) ≤ 2*A^2 * (C + 2*d*W*C) := by
  have e := weighted_scalar (d:=d) (R:=R) (W:=2*A^2) hn ho hm
    (hp.mono fun x p => div_nonneg (sq_nonneg (g x*z x)) p.le) hz (by
      filter_upwards [h] with x j
      rw [mul_pow]
      convert mul_le_mul_of_nonneg_left j (sq_nonneg (g x)) using 1 <;> ring)
  exact ⟨e.1,to_physical hm hq hd h₀ hc h₁ hr e.2⟩

#print axioms Endpoint.weighted_scalar
#print axioms Endpoint.contact

end Endpoint
end
