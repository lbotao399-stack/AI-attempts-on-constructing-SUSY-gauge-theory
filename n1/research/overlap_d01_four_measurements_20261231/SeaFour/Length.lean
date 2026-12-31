import SeaFour.Turn

/-! Uniform bound on the direction of one propagator, obtained before splitting its numerator. -/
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
variable (f k : Row n) (ax : Active β U x)
def gain (U : Config n) (f k : Row n) (c : ℝ) :=
  component U (dual f) c * component U (dual k) c

theorem gain_nn (U : Config n) (f k : Row n) (c : ℝ) : 0 ≤ gain U f k c :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem rim_nn (c : ℝ) : 0 ≤ rim c := Real.sqrt_nonneg _

include ax in
theorem weight_eq (c : ℝ) : radius c x * SeaLocal.weight x c = rim c := by
  rw [radius,SeaLocal.weight,← Real.sqrt_mul (cost_pos ax c).le,intensity,
    mul_div_cancel₀ _ (cost_pos ax c).ne',rim]

include ax hc in
theorem turn_pos_bound : ‖turn U f k c x‖ ≤ rim c * gain U f k c := by
  rw [turn_eq hc f k ax,norm_mul,Complex.norm_real,Real.norm_of_nonneg (radius_pos ax c).le]
  refine (mul_le_mul_of_nonneg_left (block_bound ax f k c) (radius_pos ax c).le).trans ?_
  rw [← weight_component ax _ hc, gain, ← weight_eq ax c]
  exact le_of_eq (by ring)

include a hc in
theorem turn_bound (hx : x ∈ Set.Icc (0:ℝ) 1) : ‖turn U f k c x‖ ≤ rim c * gain U f k c := by
  rcases hx.1.eq_or_lt with h|h
  · subst x
    apply le_of_tendsto (((turn_cont a hc f k).norm.tendsto 0).comp grid_limit)
    exact Eventually.of_forall fun j =>
      turn_pos_bound hc f k (show Active β U (grid j) from ⟨a,grid_pos j,grid_le j⟩)
  exact turn_pos_bound hc f k (show Active β U x from ⟨a,h,hx.2⟩)

include a hc in
theorem transverse_bound : ‖transverse U f k c‖ ≤ rim c * gain U f k c := by
  rcases (height_nonneg hc).eq_or_lt with h|h
  · subst c
    simp only [transverse,Complex.ofReal_zero,div_zero,norm_zero]
    exact mul_nonneg (rim_nn 0) (gain_nn U f k 0)
  have b := turn_bound a hc f k (x:=0) ⟨le_rfl,zero_le_one⟩
  rw [turn,across,along,if_neg h.ne',show radius c 0 = c by
    simp [radius,SeaRows.cost,Real.sqrt_sq h.le],div_self h.ne'] at b
  simpa using b

#print axioms XuGap.SeaFour.gain
#print axioms XuGap.SeaFour.gain_nn
#print axioms XuGap.SeaFour.rim_nn
#print axioms XuGap.SeaFour.weight_eq
#print axioms XuGap.SeaFour.turn_pos_bound
#print axioms XuGap.SeaFour.turn_bound
#print axioms XuGap.SeaFour.transverse_bound

end XuGap.SeaFour
