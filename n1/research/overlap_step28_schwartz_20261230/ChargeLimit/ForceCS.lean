import ChargeLimit.ForceFull

/-! A quadratic form version of Cauchy–Schwarz without ratios or roots.
The two measures need not have the same support. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

lemma cs_poly {A B m : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (h : m^2 ≤ A*B) (t : ℝ) :
    0 ≤ A*(t*t)+(-2*m)*t+B := by
  rcases a.eq_or_lt with ha|ha
  · have hm : m = 0 := by rw [← ha,zero_mul] at h; nlinarith
    simpa only [← ha,hm,zero_mul,mul_zero,zero_add] using b
  apply nonneg_of_mul_nonneg_right _ ha
  nlinarith [sq_nonneg (A*t-m)]

theorem integral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : X → ℝ} {F : X → ℂ} (a : ∀ x, 0 ≤ A x) (b : ∀ x, 0 ≤ B x)
    (ia : Integrable A μ) (ib : Integrable B μ) (hf : Integrable F μ)
    (h : ∀ x, ‖F x‖^2 ≤ A x * B x) :
    (∫ x, ‖F x‖ ∂μ)^2 ≤ (∫ x, A x ∂μ) * (∫ x, B x ∂μ) := by
  have hp (t : ℝ) : 0 ≤ ∫ x, A x*(t*t)+(-2*‖F x‖)*t+B x ∂μ :=
    integral_nonneg fun x => cs_poly (a x) (b x) (h x) t
  have hq (t : ℝ) :
      0 ≤ (∫ x, A x ∂μ)*(t*t) + (-2*(∫ x, ‖F x‖ ∂μ))*t + (∫ x, B x ∂μ) := by
    have is : Integrable (fun x => A x * (t*t) + -2 * ‖F x‖ * t) μ :=
      (ia.mul_const (t*t)).add ((hf.norm.const_mul (-2)).mul_const t)
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (ia.mul_const (t*t)) ((hf.norm.const_mul (-2)).mul_const t),
      ← integral_add is ib]
    exact hp t
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith only [hd]

end ChargeLimit.Force
