-- SPDX-License-Identifier: Apache-2.0
import OctoberPushAlgebra

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

private theorem product_row_error {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (F G R S : α → ℝ)
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hR : Integrable R μ) (hS : Integrable S μ) :
    (∫ p : α × α, ‖F p.1 * G p.2 - R p.1 * S p.2‖ ∂μ.prod μ) ≤
      (∫ x, ‖F x - R x‖ ∂μ) * (∫ y, ‖G y‖ ∂μ) +
      (∫ x, ‖R x‖ ∂μ) * (∫ y, ‖G y - S y‖ ∂μ) := by
  have h₁ := ((hF.sub hR).norm).mul_prod hG.norm
  have h₂ := hR.norm.mul_prod ((hG.sub hS).norm)
  have h₃ := ((hF.mul_prod hG).sub (hR.mul_prod hS)).norm
  calc
    _ ≤ ∫ p : α × α, (‖F p.1 - R p.1‖ * ‖G p.2‖ +
          ‖R p.1‖ * ‖G p.2 - S p.2‖) ∂μ.prod μ := by
        apply integral_mono h₃ (h₁.add h₂)
        intro p
        change ‖F p.1 * G p.2 - R p.1 * S p.2‖ ≤
          ‖F p.1 - R p.1‖ * ‖G p.2‖ + ‖R p.1‖ * ‖G p.2 - S p.2‖
        rw [show F p.1 * G p.2 - R p.1 * S p.2 =
          (F p.1 - R p.1) * G p.2 + R p.1 * (G p.2 - S p.2) by ring]
        simpa only [norm_mul] using norm_add_le
          ((F p.1 - R p.1) * G p.2) (R p.1 * (G p.2 - S p.2))
    _ = _ := by
        have i₁ : Integrable (fun p : α × α => ‖F p.1 - R p.1‖ * ‖G p.2‖)
            (μ.prod μ) := h₁
        have i₂ : Integrable (fun p : α × α => ‖R p.1‖ * ‖G p.2 - S p.2‖)
            (μ.prod μ) := h₂
        rw [integral_add i₁ i₂]
        exact congrArg₂ (· + ·)
          (integral_prod_mul (fun x => ‖F x - R x‖) (fun y => ‖G y‖))
          (integral_prod_mul (fun x => ‖R x‖) (fun y => ‖G y - S y‖))

/-- Variation of a product of two independent signed October readouts. -/
theorem independent_ward_push_error {c f : Side} {G : Gauge}
    (T : StepData c f) (β : ℝ) (h : T.IsKernel β G)
    (F H R S : Config G f → ℝ) (hF : Integrable F (prior G f))
    (hH : Integrable H (prior G f)) (hR : Integrable R (prior G f))
    (hS : Integrable S (prior G f)) :
    (∫ p : Config G c × Config G c,
        ‖T.push β F p.1 * T.push β H p.2 - T.push β R p.1 * T.push β S p.2‖
        ∂(prior G c).prod (prior G c)) ≤
      (∫ x, ‖F x - R x‖ ∂prior G f) * (∫ y, ‖H y‖ ∂prior G f) +
      (∫ x, ‖R x‖ ∂prior G f) * (∫ y, ‖H y - S y‖ ∂prior G f) := by
  apply (product_row_error (prior G c) _ _ _ _
    (recovered_push_integrable h F hF) (recovered_push_integrable h H hH)
    (recovered_push_integrable h R hR) (recovered_push_integrable h S hS)).trans
  exact add_le_add
    (mul_le_mul (push_difference_norm h F R hF hR) (push_norm_integral_le h H hH)
      (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
    (mul_le_mul (push_norm_integral_le h R hR) (push_difference_norm h H S hH hS)
      (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))

#print axioms independent_ward_push_error
end OctoberRecovery
