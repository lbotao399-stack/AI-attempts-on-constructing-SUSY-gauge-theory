import ChargeLimit.ScaleTest
import ChargeLimit.RadialApproximation

/-! Fourier scaling with the unnormalized test dilation in the target.
The factor is the full four-dimensional volume of a dilation. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped InnerProductSpace FourierTransform
namespace ChargeLimit.Physical

lemma inv_at_zero (f : Test) : 𝓕⁻ f 0 = ∫ a, f a := by
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  simp

lemma inv_dilate {s : ℝ} (hs : 0 < s) (f : Test) (x : X) :
    𝓕⁻ (dilate s f) x = (s:ℂ)^4 * 𝓕⁻ f (s • x) := by
  have he : Module.finrank ℝ X = 4 := by simp [X]
  rw [SchwartzMap.fourierInv_coe,SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq',Real.fourierInv_eq']
  have hh := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : X => Complex.exp (↑(2 * Real.pi * ⟪y,s • x⟫_ℝ) * Complex.I) • f y) hs.le
  rw [he,Complex.real_smul,Complex.ofReal_pow] at hh
  rw [← hh]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [dilate_apply hs,real_inner_smul_right,real_inner_smul_left,mul_inv_cancel_left₀ hs.ne']

lemma transform_small {s : ℝ} (hs : 0 < s) (f : Test) :
    dilate s (𝓕 f) = (s:ℂ)^4 • 𝓕 (dilate s⁻¹ f) := by
  have hi : Function.Injective (fourierInvCLM ℂ Test) :=
    Function.LeftInverse.injective (g:=fun f : Test => 𝓕 f) (fun f => fourier_fourierInv_eq f)
  apply hi
  rw [map_smul]
  change 𝓕⁻ (dilate s (𝓕 f)) = (s:ℂ)^4 • 𝓕⁻ (𝓕 (dilate s⁻¹ f))
  rw [fourierInv_fourier_eq]
  ext x
  rw [inv_dilate hs,fourierInv_fourier_eq,smul_apply,dilate_apply (inv_pos.mpr hs),
    inv_inv,smul_eq_mul]

end ChargeLimit.Physical
