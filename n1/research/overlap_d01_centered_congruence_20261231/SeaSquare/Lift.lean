import SeaSquare.Congruence
import SeaSquare.Naturality

/-! An undivided original-word model of every labeled centered Pfaffian. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
def packet (f : Fin (2*d) → Row n) (p : Profile U (2*d)) (m : ℝ) :=
  slice (liftRow U ∘ f) p m

theorem packet_all (U : Config n) (f : Fin (2*d) → Row n) (m : ℝ) :
    ∑ p : Profile U (2*d), packet f p m =
      fieldWord U m (2*d) (liftRow U ∘ f) :=
  SeaRoster.complete U _ _

theorem packet_cont (f : Fin (2*d) → Row n) (p : Profile U (2*d)) :
    Continuous (packet f p) :=
  continuous_deg (word_deg U (2*d) (fun i => painted (liftRow U (f i)) (p i)))

include ax in
theorem packet_eq (f : Fin (2*d) → Row n) (p : Profile U (2*d)) :
    packet f p x = vacuum U x * expansion (kernelEntry x) d f p := by
  rw [packet,resolved ax]
  exact congrArg (vacuum U x * ·)
    (expansion_map (liftRow U) (fun f g c e => lift_line ax c f g e) d f p)

#print axioms XuGap.SeaSquare.packet
#print axioms XuGap.SeaSquare.packet_all
#print axioms XuGap.SeaSquare.packet_cont
#print axioms XuGap.SeaSquare.packet_eq

end XuGap.SeaSquare
