-- SPDX-License-Identifier: Apache-2.0
import OctoberMomentumShell
import YM.Gauge.Casimir

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Stationary YM.Stationary.Audience MeasureTheory Set

/-- The original homogeneous transverse kernel is nonpositive direction by direction. -/
theorem pole_nonpositive {G : Gauge} (hG : G.Simple) (k : Track) :
    poleVec G k ≤ 0 := by
  have coord : (k 1)^2 ≤ flay k^2 := by
    rw [orbit_sqr]
    exact Finset.single_le_sum (f:=fun i : Axis => (k i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  by_cases zero : flay k = 0
  · simp [poleVec,zero]
  have pos := lt_of_le_of_ne (orbit_nonneg k) (Ne.symm zero)
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (Gauge.casimir_pos hG).le)
  have leading : (k 1)^2/flay k^6 ≤ (flay k^4)⁻¹ := by
    apply (div_le_iff₀ (pow_pos pos _)).mpr
    calc
      _ ≤ flay k^2 := coord
      _ = _ := by field_simp
  have mixed : 0 ≤ 4*(k 1)^2*(k 0)^2/flay k^8 := by positivity
  linarith

/-- Replacing the complex regulated integrand by minus its modulus preserves
    exactly the published shell comparison, with no enlargement of D. -/
theorem waves_modulus {G : Gauge} (hG : G.Simple) {D μ : ℝ} {F : Track → ℂ}
    (wave : Waves2 D μ F G) : Waves2 D μ (fun k => -(‖F k‖ : ℂ)) G := by
  intro k cube hk
  have bound := abs_norm_sub_norm_le (F k) (poleVec G k : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (pole_nonpositive hG k)] at bound
  have same : ‖-(‖F k‖ : ℂ) - (poleVec G k : ℂ)‖ = |‖F k‖ - -poleVec G k| := by
    rw [← Complex.ofReal_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [← abs_neg]
    congr 1
    ring
  exact same ▸ bound.trans (wave k cube hk)

/-- The logarithmic coefficient also controls the total variation on every
    resolved shell. The error is the original signed shell error. -/
theorem shell_total_variation {G : Gauge} (hG : G.Simple) {D μ r R : ℝ} {F : Track → ℂ}
    (integrable : IntegrableOn (fun x : Gaia => ‖F (exileE x)‖) (orbShell r) volume)
    (wave : Waves2 D μ F G) (hr : 0 < r) (hμ : μ ≤ r) (hrR : r ≤ R) (hR : R ≤ 1) :
    |cartWeight * (∫ x in orbShell r \ orbShell R, ‖F (exileE x)‖) -
      G.slopeConstant * Real.log (R/r)| ≤
      cartWeight * D * (2*Real.pi^2*(R-r) + Real.pi^2*μ^2*(r⁻¹^2-R⁻¹^2)) := by
  have negInt : IntegrableOn (fun x : Gaia => -‖F (exileE x)‖) (orbShell r) volume := integrable.neg
  have neg := lattice_shell_error (G:=G) (F:=fun k => -(‖F k‖ : ℂ))
    (by simpa only [Complex.neg_re, Complex.ofReal_re] using negInt)
    (waves_modulus hG wave) hr hμ hrR hR
  simp only [Complex.neg_re,Complex.ofReal_re, integral_neg,mul_neg] at neg
  rw [abs_sub_comm,sub_eq_add_neg,add_comm (G.slopeConstant * _)]
  exact neg

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.pole_nonpositive
#print axioms OctoberRecovery.Stationary.waves_modulus
#print axioms OctoberRecovery.Stationary.shell_total_variation
