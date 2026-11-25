-- SPDX-License-Identifier: Apache-2.0
import OctoberPoleVariation

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Stationary YM.Stationary.Audience MeasureTheory Set

/-- The complex remainder has uniformly bounded total variation on the full
    logarithmic annulus. This estimate applies before any angular smearing. -/
theorem integrated_pole_error {G : Gauge} {D μ : ℝ} {F : Track → ℂ}
    (wave : Waves2 D μ F G) (pos : 0 < μ) (small : μ ≤ 1)
    (paid : IntegrableOn (fun x : Gaia => F (exileE x)) (orbShell μ) volume) :
    (∫ x in orbShell μ, ‖F (exileE x) - (poleVec G (exileE x) : ℂ)‖) ≤
      D * Real.pi^2 * (2*(1-μ)+(1-μ^2)) := by
  have pole : IntegrableOn (fun x : Gaia => (poleVec G (exileE x) : ℂ)) (orbShell μ) volume :=
    Complex.ofRealCLM.integrable_comp (poleBudget (G:=G) pos)
  have radial (n : ℕ) : IntegrableOn (fun x : Gaia => (‖x‖^n)⁻¹) (orbShell μ) volume := by
    simpa using geoS pos (fun _ => 1) continuous_const n
  have first := (radial 3).const_mul D
  have second := (radial 6).const_mul (D*μ^2)
  calc
    _ ≤ ∫ x in orbShell μ, D*(‖x‖^3)⁻¹+(D*μ^2)*(‖x‖^6)⁻¹ := by
      apply integral_mono_ae (paid.sub pole).norm (first.add second)
      filter_upwards [ae_restrict_mem (μ:=volume) (shell_meas (μ:=μ))] with x hx
      exact (wave _ (cradleFront _ (shell_on hx)) hx.1.le).trans_eq (by rw [div_eq_mul_inv,div_eq_mul_inv]; rfl)
    _ = _ := by
      rw [integral_add first second,integral_const_mul,integral_const_mul,
        (peel_p μ pos small).1,(peel_p μ pos small).2]
      field_simp

/-- A bounded angular or momentum-dependent detector costs its actual
    sup-norm in the one-loop error. -/
theorem weighted_pole_error {G : Gauge} {D μ : ℝ} {F : Track → ℂ} (w : Gaia → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (bound : ∀ x ∈ orbShell μ, ‖w x‖ ≤ A)
    (wave : Waves2 D μ F G) (pos : 0 < μ) (small : μ ≤ 1)
    (paid : IntegrableOn (fun x : Gaia => F (exileE x)) (orbShell μ) volume) :
    ‖∫ x in orbShell μ, w x * (F (exileE x) - (poleVec G (exileE x) : ℂ))‖ ≤
      A * (D * Real.pi^2 * (2*(1-μ)+(1-μ^2))) := by
  have pole : IntegrableOn (fun x : Gaia => (poleVec G (exileE x) : ℂ)) (orbShell μ) volume :=
    Complex.ofRealCLM.integrable_comp (poleBudget (G:=G) pos)
  have upper := (paid.sub pole).norm.const_mul A
  apply (norm_integral_le_of_norm_le upper ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integrated_pole_error wave pos small paid) hA
  filter_upwards [ae_restrict_mem (μ:=volume) (shell_meas (μ:=μ))] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (bound x hx) (norm_nonneg _)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.integrated_pole_error
#print axioms OctoberRecovery.Stationary.weighted_pole_error
