import SeaFour.Mark

/-! Independent fixed masks on the centered, physically scaled and direct parts of one pair. -/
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
theorem damp_path (b : Mark) (ht : 0 ≤ t) (hu : t ≤ 1) :
    PathBound t 1 1 (fun m => (damp b m:ℂ)) := by
  apply negative_path (v:=damp b) ht
  · exact fun _ h => sub_nonneg.mpr ((mul_le_of_le_one_left h.1 b.upper).trans (h.2.trans hu))
  · exact fun _ _ _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h b.lower) _
  · simp [damp]

def width (U : Config n) (f k : Row n) (c t : ℝ) :=
  (rim c + radius c t) * gain U f k c

include a hc in
theorem line_path (b : Mark) (ht : 0 ≤ t) (hu : t ≤ 1) :
    PathBound t (width U f k c t) 3 (reading U f k c b) := by
  have h := prod_path (damp_path b ht hu)
    (prod_path (multiplier _ b.size t) (turn_path a hc f k ht hu))
  have d : ‖b.direct * contactAt U f k c‖ ≤ gain U f k c := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.cap).trans (contact_bound U f k c)
  have e := prod_path (radial_path a hc ht) (multiplier _ d t)
  rw [width,add_mul]
  simpa only [one_mul] using sum_path h e (M:=3) (by norm_num) (by norm_num)

#print axioms XuGap.SeaFour.damp_path
#print axioms XuGap.SeaFour.width
#print axioms XuGap.SeaFour.line_path

end XuGap.SeaFour
