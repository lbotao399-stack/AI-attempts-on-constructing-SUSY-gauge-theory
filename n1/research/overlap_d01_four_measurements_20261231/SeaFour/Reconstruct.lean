import SeaFour.Assembly

/-! Summing all labeled height pairs recovers the original four-source coefficient. -/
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
variable (f g h k : Row n) (ax : Active β U x)
def whole (U : Config n) (f g h k : Row n) (m : ℝ) :=
  ∑ c ∈ spectrumRows U, ∑ d ∈ spectrumRows U, assembly U f g h k c d m

theorem unselect (U : Config n) (m : ℝ) :
    (∑ c ∈ spectrumRows U, ∑ d ∈ spectrumRows U,
      slotLine U m c f g * slotLine U m d h k) =
      line (SeaRows.raw U m) f g * line (SeaRows.raw U m) h k := by
  simp only [slotLine,← Finset.mul_sum,← Finset.sum_mul,uncut]

include a in
theorem whole_cont : Continuous (whole U f g h k) :=
  continuous_finset_sum _ fun _ p => continuous_finset_sum _ fun _ q =>
    assembly_cont a p q f g h k

include ax in
theorem reconstruct (px : 0 ≤ (vacuum U x).re) :
    whole U f g h k x = fieldWord U x 4 ![f,g,h,k] := by
  unfold whole
  calc
    _ = ∑ c ∈ spectrumRows U, ∑ d ∈ spectrumRows U, vacuum U x * (
          slotLine U x c f g * slotLine U x d h k -
          slotLine U x c f h * slotLine U x d g k +
          slotLine U x c f k * slotLine U x d g h) := by
      exact Finset.sum_congr rfl fun _ p => Finset.sum_congr rfl fun _ q =>
        assembly_eq p q f g h k ax px
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,slotLine,uncut,
        four_word f g h k ax]

#print axioms XuGap.SeaFour.whole
#print axioms XuGap.SeaFour.unselect
#print axioms XuGap.SeaFour.whole_cont
#print axioms XuGap.SeaFour.reconstruct

end XuGap.SeaFour
