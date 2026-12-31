import SeaFour.Angle

/-! The imaginary and real coordinates vary in opposite directions even for tiny heights. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
theorem along_nn (c : ℝ) (hx : 0 ≤ x) : 0 ≤ along c x := by
  by_cases h : c = 0
  · simp [along,h]
  rw [along,if_neg h]
  exact div_nonneg (mul_nonneg hx (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

include hc in
theorem across_nn (m : ℝ) : 0 ≤ across c m :=
  div_nonneg (height_nonneg hc) (Real.sqrt_nonneg _)

include a hc

theorem across_le (m : ℝ) : across c m ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  nlinarith only [circle a hc m,sq_nonneg (along c m)]

theorem along_le (m : ℝ) : along c m ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  nlinarith only [circle a hc m,sq_nonneg (across c m)]

theorem radius_rise (hx : 0 ≤ x) (h : x ≤ y) : radius c x ≤ radius c y := by
  apply Real.sqrt_le_sqrt
  rw [cost_eq,cost_eq]
  exact level_mono (gap_to_one a hc) hx h

theorem across_falls (hx : 0 ≤ x) (h : x ≤ y) : across c y ≤ across c x := by
  rcases (height_nonneg hc).eq_or_lt with s|s
  · subst c; simp [across]
  exact div_le_div_of_nonneg_left s.le (s.trans_le (radius_floor a hc x)) (radius_rise a hc hx h)

theorem along_rises (hx : 0 ≤ x) (h : x ≤ y) : along c x ≤ along c y := by
  apply le_of_sq_le_sq _ (along_nn c (hx.trans h))
  linarith only [circle a hc x,circle a hc y,
    pow_le_pow_left₀ (across_nn hc y) (across_falls a hc hx h) 2]

#print axioms XuGap.SeaFour.along_nn
#print axioms XuGap.SeaFour.across_nn
#print axioms XuGap.SeaFour.across_le
#print axioms XuGap.SeaFour.along_le
#print axioms XuGap.SeaFour.radius_rise
#print axioms XuGap.SeaFour.across_falls
#print axioms XuGap.SeaFour.along_rises

end XuGap.SeaFour
