import ActualOldAmbientProductBorel432
import ActualOldFrameAmbientVelocitySmooth432
import ActualOldMatrixBorelInstances432
import ActualOldOrderedCompactMinExists432
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Literal original actual ambient physical array, completed H
and input slope, totalized actual inverse and velocity Borel.
No independent reverse variables sampled; true U and U^-1. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFrameRowMinimizer851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
variable {K:Type*}[MeasurableSpace K]
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A" => ActualFrameInput n
local notation "Z" => FrameVec I
local notation "F" => ActualOldFrameAmbient432 n

theorem actualOldBorelRealMatrixInverse432{m:Type*}[Fintype m][DecidableEq m]:
    Measurable (fun H:Matrix m m ℝ=>H⁻¹):=by
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

theorem actualOldPhysicalAmbientMeasurable432:
    Measurable (actualOldFrameAmbientPhysical432 : Config n→F):=by
  unfold actualOldFrameAmbientPhysical432
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro e
    exact actualOldCompactFundamentalContinuous432.measurable.comp (measurable_pi_apply e)
  · apply measurable_pi_iff.mpr
    intro e
    exact actualOldCompactFundamentalContinuous432.measurable.comp ((measurable_pi_apply e).inv)


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBorelRealMatrixInverse432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalAmbientMeasurable432
