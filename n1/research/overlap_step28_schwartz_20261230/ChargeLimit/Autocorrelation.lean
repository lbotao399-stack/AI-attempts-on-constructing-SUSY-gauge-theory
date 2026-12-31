import ChargeLimit.EvenWindow
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The normalized windows in the flux estimate are exactly
autocorrelations of the spatial tests in the reflected pair. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}

def corr (φ : Profile) (z : Space) := ∫ y, φ y * φ (y-z)

lemma corr_convolution (φ : Profile) :
    corr φ = convolution φ (fun x => φ (-x)) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext z
  rw [convolution_mul]
  simp only [corr,neg_sub]

lemma corr_even (φ : Profile) (z : Space) : corr φ (-z) = corr φ z := by
  rw [corr,corr,← integral_add_right_eq_self (fun y => φ y * φ (y-z)) z]
  simp [mul_comm]

lemma corr_zero (φ : Profile) : corr φ 0 = ∫ y, φ y ^ 2 := by
  simp [corr,sq]

structure Shape (φ : Profile) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  unit : (∫ y, φ y ^ 2) = 1

lemma Shape.window (p : Shape φ) : ∃ B, Window (corr φ) B := by
  have hc : HasCompactSupport (fun x => φ (-x)) :=
    p.compact.comp_homeomorph (Homeomorph.neg Space)
  have hd : Continuous (fun x => φ (-x)) := p.smooth.continuous.comp continuous_neg
  apply quadratic _ _ (corr_even _) ((corr_zero φ).trans p.unit)
  · rw [corr_convolution]
    exact p.compact.contDiff_convolution_left _ p.smooth hd.locallyIntegrable
  · rw [corr_convolution]
    exact p.compact.convolution _ hc

theorem corr_scale (φ : Profile) (hR : 0 < R) (z : Space) :
    corr (scale φ R) z = R^3 * scale (corr φ) R z := by
  rw [corr,volume_scale _ hR]
  simp only [scale,corr,smul_sub,inv_smul_smul₀ hR.ne']

end ChargeLimit.VacuumSign
