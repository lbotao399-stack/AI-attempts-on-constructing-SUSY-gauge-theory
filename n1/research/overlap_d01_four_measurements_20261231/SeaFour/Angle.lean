import SeaFour.Radius

/-! Continuous quarter-circle coordinates, with the constant direction on the original kernel. -/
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
def across (c m : ℝ) := c / radius c m

def along (c m : ℝ) := if c = 0 then 1 else m * rim c / radius c m

include a hc

theorem radius_floor (m : ℝ) :
    c ≤ radius c m := by
  have b := height_nonneg hc
  have e := sub_nonneg.mpr (gap_to_one a hc)
  rw [radius,cost_eq,level]
  exact (Real.le_sqrt b (by positivity)).mpr (le_add_of_nonneg_right (by positivity))

theorem across_cont : Continuous (across c) := by
  rcases (height_nonneg hc).eq_or_lt with h|h
  · subst c
    simp [funext (show ∀ m, across 0 m = 0 from fun m => zero_div _)]
    exact continuous_const
  exact continuous_const.div (radius_cont c) fun m => (h.trans_le (radius_floor a hc m)).ne'

theorem along_cont : Continuous (along c) := by
  rcases (height_nonneg hc).eq_or_lt with h|h
  · subst c
    rw [show along 0 = fun _ => 1 by ext m; simp [along]]
    exact continuous_const
  have e : along c = fun m => m * rim c / radius c m := by
    ext m
    rw [along,if_neg h.ne']
  rw [e]
  exact (continuous_id.mul continuous_const).div (radius_cont c)
    fun m => (h.trans_le (radius_floor a hc m)).ne'

theorem circle (m : ℝ) : (across c m)^2 + (along c m)^2 = 1 := by
  rcases (height_nonneg hc).eq_or_lt with h|h
  · subst c; simp [across,along]
  have p := h.trans_le (radius_floor a hc m)
  rw [across,along,if_neg h.ne',div_pow,div_pow,← add_div,
    div_eq_iff (pow_ne_zero _ p.ne'),one_mul,mul_pow,rim_sq a hc]
  have q : 0 ≤ SeaRows.cost m c := by
    rw [cost_eq];exact level_nn (sq_nonneg _) (gap_to_one a hc) _
  rw [radius,Real.sq_sqrt q,SeaRows.cost]; ring

#print axioms XuGap.SeaFour.across
#print axioms XuGap.SeaFour.along
#print axioms XuGap.SeaFour.radius_floor
#print axioms XuGap.SeaFour.across_cont
#print axioms XuGap.SeaFour.along_cont
#print axioms XuGap.SeaFour.circle

end XuGap.SeaFour
