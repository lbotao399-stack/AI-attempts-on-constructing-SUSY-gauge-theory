import SeaLocal.Price

/-! Pay one inverse line, with the complete zero eigenspace left in the native vacuum. -/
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

include ax h px py
theorem zero_removal (hc : (0:ℝ) ∈ spectrumRows U) :
    (vacuum U x).re * y ≤ (vacuum U y).re * x := by
  have lo : (2:ℝ) ≤ count U 0 := by
    rw [count_eq]
    exact_mod_cast low_copies ax.1 hc zero_lt_one
  have p := ax.2.1
  have b : 1 ≤ x * totalSlope U x := by
    have a : slope U x 0 ≤ totalSlope U x :=
      Finset.single_le_sum (f:=slope U x) (fun _ hc' => slope_nonneg ax hc') hc
    apply le_trans _ (mul_le_mul_of_nonneg_left a p.le)
    rw [slope,intensity,show cost x 0 = x^2 by simp [cost]]
    rw [show x * (x/2 * count U 0 * ((1-(0:ℝ)^2)/x^2)) = count U 0/2 by field_simp; ring]
    linarith
  linarith only [mul_le_mul_of_nonneg_right (slope_charge ax h px py) p.le,
    mul_le_mul_of_nonneg_left b (mul_nonneg px (sub_nonneg.mpr h))]

theorem mass_removal (hy : y ≤ 1) (hc : c ∈ spectrumRows U) :
    (vacuum U x).re ^ 2 * cost y c ≤ (vacuum U y).re ^ 2 * cost x c := by
  rcases (height_nonneg hc).eq_or_lt with e|e
  · subst c
    rw [show cost x 0 = x^2 by simp [cost],show cost y 0 = y^2 by simp [cost],
      ← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg px (ax.2.1.le.trans h)) (zero_removal ax h px py hc) _
  have mon := pf_mono U ax.1 ax.2.1.le h px py
  rcases (height_unit ax hc).eq_or_lt with v|v
  · subst c
    rw [show cost y 1 = 1 by unfold cost; ring,show cost x 1 = 1 by unfold cost; ring,mul_one,mul_one]
    exact
      pow_le_pow_left₀ px mon 2
  rw [sq,sq,mul_assoc,mul_assoc]
  exact mul_le_mul mon (pf_level U ax.1 ax.2.1.le h px py hc e v)
    (mul_nonneg px (cost_pos (show Active β U y from ⟨ax.1, ax.2.1.trans_le h, by assumption⟩) c).le) py

#print axioms XuGap.SeaLocal.zero_removal
#print axioms XuGap.SeaLocal.mass_removal

end XuGap.SeaLocal
