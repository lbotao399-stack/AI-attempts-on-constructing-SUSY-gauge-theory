import SeaLocal.Slope

/-! Combine complete height costs before using any vacuum normalization. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

def totalSlope (U : Config n) (x : ℝ) : ℝ := ∑ c ∈ spectrumRows U, slope U x c

include ax h px py

theorem product_slopes :
    (vacuum U x).re * ∏ c ∈ spectrumRows U, (1 + (y-x)*slope U x c) ≤
    (vacuum U y).re := by
  have d := sub_nonneg.mpr h
  have k (c) (hc : c ∈ spectrumRows U) : 0 ≤ 1 + (y-x)*slope U x c :=
    add_nonneg zero_le_one (mul_nonneg d (slope_nonneg ax hc))
  rw [← pow_le_pow_iff_left₀ (mul_nonneg px (Finset.prod_nonneg k)) py (by decide : (4:ℕ) ≠ 0),
    mul_pow,pf_product ax.1,pf_product ax.1,mul_comm,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod _ (fun _ hc => spectral_slope ax h hc)
  exact fun c hc => mul_nonneg (pow_nonneg (k c hc) _) (pow_nonneg (cost_pos ax c).le _)

theorem slope_charge :
    (y-x) * ((vacuum U x).re * totalSlope U x) ≤
      (vacuum U y).re - (vacuum U x).re := by
  have e := mul_le_mul_of_nonneg_left
    (sum_bound (spectrumRows U) (fun c => (y-x)*slope U x c)
      (fun _ hc => mul_nonneg (sub_nonneg.mpr h) (slope_nonneg ax hc))) px
  rw [← Finset.mul_sum] at e
  unfold totalSlope
  linarith only [e.trans (product_slopes ax h px py)]

#print axioms XuGap.SeaLocal.totalSlope
#print axioms XuGap.SeaLocal.product_slopes
#print axioms XuGap.SeaLocal.slope_charge

end XuGap.SeaLocal
