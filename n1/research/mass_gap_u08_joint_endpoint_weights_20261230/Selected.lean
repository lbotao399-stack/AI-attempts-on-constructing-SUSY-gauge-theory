import Endpoint.Contact
import Mathlib.Algebra.QuadraticDiscriminant

/-! Selection by any square-integrable charge under the full uncut weight, even one supported on a null event. -/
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
variable {χ : Ω → ℝ}

theorem cauchy_weight {A B C : Ω → ℝ}
    (ha : Integrable A μ) (hb : AEStronglyMeasurable B μ) (hc : Integrable C μ)
    (q : ∀ᵐ ω ∂μ, ∀ x : ℝ, 0 ≤ A ω * (x*x) + (2 * B ω)*x + C ω) :
    Integrable B μ ∧ (∫ ω, B ω ∂μ)^2 ≤ (∫ ω, A ω ∂μ) * (∫ ω, C ω ∂μ) := by
  have j : Integrable B μ := by
    refine (ha.add hc).mono' hb ?_
    filter_upwards [q] with ω t
    rw [Real.norm_eq_abs,Pi.add_apply]
    exact abs_le.mpr ⟨by linarith [t 1,t (-1)], by linarith [t 1,t (-1)]⟩
  refine ⟨j,?_⟩
  have d : discrim (∫ ω, A ω ∂μ) (2 * ∫ ω, B ω ∂μ) (∫ ω, C ω ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro x
    have r := integral_nonneg_of_ae (q.mono fun _ t => t x)
    have e := (ha.mul_const (x*x)).add ((j.const_mul 2).mul_const x)
    change Integrable (fun ω => A ω * (x*x) + 2*B ω*x) μ at e
    rw [integral_add e hc, integral_add (ha.mul_const _) ((j.const_mul 2).mul_const x),
      integral_mul_const,integral_mul_const,integral_const_mul] at r
    exact r
  unfold discrim at d
  linarith

theorem select_mean (hn : ∀ᵐ x ∂μ, 0 < n x)
    (ha : Integrable (fun x => χ x^2 * n x) μ)
    (hb : AEStronglyMeasurable (fun x => χ x*z x) μ)
    (hc : Integrable (fun x => z x^2 / n x) μ) :
    Integrable (fun x => χ x*z x) μ ∧
    (∫ x, χ x*z x ∂μ)^2 ≤ (∫ x, χ x^2*n x ∂μ) * (∫ x, z x^2/n x ∂μ) := by
  refine cauchy_weight ha hb hc ?_
  filter_upwards [hn] with x e
  intro t
  rw [add_comm,← sub_neg_eq_add,sub_nonneg,le_div_iff₀ e]
  linarith only [sq_nonneg (χ x * n x * t + z x)]

#print axioms Endpoint.cauchy_weight
#print axioms Endpoint.select_mean

end Endpoint
end
