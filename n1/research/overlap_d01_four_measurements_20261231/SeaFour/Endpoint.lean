import SeaFour.Reconstruct

/-! Recovery on actual rows at the raw vacuum endpoint. -/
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
variable (r : FixedRegulator) (U : r.gaugeConfig) (f g h k : Row r.geometry.n)
variable (a : gaugeDensity r.beta U ≠ 0) {x : ℝ}

include a in
theorem original_pos (hx : 0 < x) (hu : x ≤ 1) :
    whole U f g h k x = fieldWord U x 4 ![f,g,h,k] :=
  reconstruct f g h k (show Active r.beta U x from ⟨a,hx,hu⟩)
    (ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U a x hx hu).le

include a in
theorem original_zero :
    whole U f g h k 0 = fieldWord U 0 4 ![f,g,h,k] := by
  have v := ((whole_cont a f g h k).tendsto 0).comp grid_limit
  have z := ((continuous_deg (word_deg U 4 ![f,g,h,k])).tendsto 0).comp grid_limit
  exact tendsto_nhds_unique (v.congr' (Eventually.of_forall fun i =>
    original_pos r U f g h k a (grid_pos i) (grid_le i))) z

theorem readout (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (gaugeDensity r.beta U : ℂ) * whole U f g h k x =
      (gaugeDensity r.beta U : ℂ) * fieldWord U x 4 ![f,g,h,k] := by
  by_cases b : gaugeDensity r.beta U = 0
  · simp [b]
  rcases hx.1.eq_or_lt with e|e
  · subst x
    rw [original_zero r U f g h k b]
  rw [original_pos r U f g h k b e hx.2]

#print axioms XuGap.SeaFour.original_pos
#print axioms XuGap.SeaFour.original_zero
#print axioms XuGap.SeaFour.readout

end XuGap.SeaFour
