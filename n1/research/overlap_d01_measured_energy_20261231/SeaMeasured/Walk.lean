import SeaMeasured.Spin
import SeaMeasured.Colour

/-! Microscopic paths use the original seam, ordered SU(2) product, and a fixed complex amplitude. -/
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
variable {n : ℕ} [NeZero n]
structure Route (n : ℕ) [NeZero n] where
  root : Label n
  tip : Site n
  steps : Walk root.1 tip
  phase : ℂ
  size : ‖phase‖ ≤ 1

variable (i : Fin 4) (e : Route n)

def endpoint : Config n → Row n :=
  e.phase • SeaRoots.segment e.steps i e.root.2

theorem endpoint_weyl (x : Config n) : Weyl (dual (endpoint i e x)) (signSpin i) :=
  block_weyl i (confined e.steps i e.root.2 e.phase x)

theorem endpoint_block (x : Config n) :
    ‖col (endpoint i e x)‖ ≤ 1 ∧ Confined (colours e.tip i) (endpoint i e x) := by
  refine ⟨?_,confined e.steps i e.root.2 e.phase x⟩
  rw [endpoint,Pi.smul_apply,rotated_norm]
  exact e.size

theorem endpoint_root : Rooted e.root (endpoint i e) :=
  SeaRoots.scaled _ (segment_root e.steps i e.root.2)

theorem endpoint_cont : Continuous (endpoint i e) :=
  (continuous_const (y:=e.phase)).smul (segment_cont e.steps i e.root.2)

#print axioms XuGap.SeaMeasured.Route
#print axioms XuGap.SeaMeasured.endpoint
#print axioms XuGap.SeaMeasured.endpoint_weyl
#print axioms XuGap.SeaMeasured.endpoint_block
#print axioms XuGap.SeaMeasured.endpoint_root
#print axioms XuGap.SeaMeasured.endpoint_cont

end XuGap.SeaMeasured
