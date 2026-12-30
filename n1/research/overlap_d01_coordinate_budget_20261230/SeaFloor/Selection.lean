import SeaFloor.RowTrace
import SeaFloor.Averaging

/-! A deterministic coordinate chosen at the stage level pays at least the mean budget. Its choice precedes the field sample. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

include hs in
theorem aggregate :
    (∑ _ : Slot s.reference.geometry.n, s.mass * gain s.reference.geometry.n) ≤
      ∑ j, budget s (readRow s j) :=
  integrate_prices hs (readRow s) (fun _ => continuous_const)
    (fun _ hu => price_floor hu s.reference.geometry.lower)

include hs in
theorem select_coordinate :
    ∃ j : Slot s.reference.geometry.n,
      s.mass * gain s.reference.geometry.n ≤ budget s (readRow s j) := by
  by_contra! h
  have e := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=Slot s.reference.geometry.n))
    (fun j _ => h j)
  exact not_lt_of_ge (aggregate hs) e

include hs in
theorem stage_floor : 0 < s.mass * gain s.reference.geometry.n :=
  mul_pos (residual_mass_pos s hs) (gain_pos _)

#print axioms XuGap.SeaFloor.aggregate
#print axioms XuGap.SeaFloor.select_coordinate
#print axioms XuGap.SeaFloor.stage_floor

end XuGap.SeaFloor
