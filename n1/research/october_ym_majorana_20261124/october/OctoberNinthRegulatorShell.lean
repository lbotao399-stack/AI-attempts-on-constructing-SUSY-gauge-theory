-- SPDX-License-Identifier: Apache-2.0
import OctoberMomentumShell

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Stationary YM.Stationary.Audience MeasureTheory Set

/-- The radial integral for the ninth inverse-power October regulator. -/
theorem radial_twenty_four {r : ℝ} (pos : 0 < r) (small : r ≤ 1) :
    (∫ x : Gaia in orbShell r, (‖x‖^24)⁻¹) = 2*Real.pi^2*((r⁻¹^20-1)/20) := by
  have outside : (0:ℝ) ∉ uIcc r 1 := by
    rw [uIcc_of_le small]
    exact fun hit => pos.not_ge hit.1
  rw [shell_turn r pos small (fun x => (x^24)⁻¹)]
  apply congr_arg (2*Real.pi^2 * ·)
  rw [intervalIntegral.integral_congr (g:=fun x : ℝ => x^(-21:ℤ)),
    integral_zpow (n:=(-21:ℤ)) (Or.inr ⟨by norm_num,outside⟩)]
  · norm_num
    field_simp
    ring
  intro x hx
  have nonzero : x ≠ 0 := fun he => outside (he ▸ hx)
  field_simp

/-- Consequence of the sharpened bare, real-momentum pointwise remainder.
    Both endpoint powers and the four-dimensional volume factor are retained. -/
theorem ninth_shell_remainder {G : Gauge} {F : Track → ℂ} {C μ r R : ℝ}
    (hr : 0 < r) (order : r ≤ R) (small : R ≤ 1)
    (bound : ∀ x : Gaia, x ∈ orbShell r \ orbShell R →
      ‖F (exileE x) - (poleVec G (exileE x) : ℂ)‖ ≤ C/‖x‖^3+(C*μ^20)/‖x‖^24) :
    ‖∫ x in orbShell r \ orbShell R, F (exileE x) - (poleVec G (exileE x) : ℂ)‖ ≤
      2*Real.pi^2*C*((R-r)+μ^20*(r⁻¹^20-R⁻¹^20)/20) := by
  let I := orbShell r \ orbShell R
  have nested : orbShell R ⊆ orbShell r := fun _ hx => ⟨order.trans_lt hx.1,hx.2⟩
  have geo (n : ℕ) : IntegrableOn (fun x : Gaia => (‖x‖^n)⁻¹) (orbShell r) volume := by
    simpa using geoS hr (fun _ => 1) continuous_const n
  have split (n : ℕ) : (∫ x : Gaia in I, (‖x‖^n)⁻¹) =
      (∫ x : Gaia in orbShell r, (‖x‖^n)⁻¹)-(∫ x : Gaia in orbShell R, (‖x‖^n)⁻¹) :=
    setIntegral_sdiff shell_meas (geo n) nested
  have low := ((geo 3).mono_set (show I ⊆ orbShell r from sdiff_subset)).const_mul C
  have high := ((geo 24).mono_set (show I ⊆ orbShell r from sdiff_subset)).const_mul (C*μ^20)
  apply (norm_integral_le_of_norm_le (low.add high) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add low high,integral_const_mul,integral_const_mul,split,split,
      (peel_p r hr (order.trans small)).1,(peel_p R (hr.trans_le order) small).1,
      radial_twenty_four hr (order.trans small),radial_twenty_four (hr.trans_le order) small]
    ring
  filter_upwards [ae_restrict_mem (μ:=volume) (shell_meas.diff shell_meas : MeasurableSet I)] with x hx
  simpa only [div_eq_mul_inv,Pi.add_apply] using bound x hx

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.radial_twenty_four
#print axioms OctoberRecovery.Stationary.ninth_shell_remainder
