import SeaMeasured.Gram

/-! The longer of two ordered shortest paths has a stretch separated from every point of the other one. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
variable {X H L G n c C a b k D M T : ℝ}
theorem separated (order : b ≤ a) (endpt : k ≤ 2*D)
    (paths : a - k ≤ n + L)
    (triangle : 100*D < k + L + (b - n)) :
    48*D < L := by
  linarith only [order,endpt,paths,triangle]

theorem longer (order : b ≤ a) (far : 100*D < a+b) : 50*D < a := by
  linarith

#print axioms XuGap.SeaMeasured.separated
#print axioms XuGap.SeaMeasured.longer

end XuGap.SeaMeasured
