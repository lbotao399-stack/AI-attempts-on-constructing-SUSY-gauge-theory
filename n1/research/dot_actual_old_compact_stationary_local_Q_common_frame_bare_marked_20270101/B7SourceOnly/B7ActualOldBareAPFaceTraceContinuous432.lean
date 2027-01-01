import B7ActualOldBareAPCollarWeightIntegrable432
import XuGap.ActualU1GaugeContinuityU01

/-! Actual old A/P face trace measurable by genuine fixed stored group
coordinates and literal cover lift continuity. Source-only. -/
noncomputable section
namespace B7ActualOldBarePartition
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actual_faceTrace_continuous :Continuous (faceTrace (n:=n)):=by
  unfold faceTrace
  apply continuous_finset_sum
  intro x hx
  apply continuous_finset_sum
  intro μ hμ
  apply continuous_finset_sum
  intro ν hν
  by_cases h:μ<ν
  · simp only [if_pos h]
    exact (traceReal_continuous.comp (plaquette_continuous x μ ν)).div_const _
  · simp [h]

theorem actual_magneticLift_continuous : Continuous (LatticeGap.Magnetic.lift (n:=n)):=by
  apply continuous_pi
  intro e
  unfold LatticeGap.Magnetic.lift
  exact (continuous_const.mul (continuous_apply _)).mul continuous_const

theorem actual_magneticFaceTrace_continuous :Continuous (magneticFaceTrace (n:=n)):=by
  unfold magneticFaceTrace
  apply continuous_finset_sum
  intro x hx
  apply continuous_finset_sum
  intro μ hμ
  apply continuous_finset_sum
  intro ν hν
  by_cases h:μ<ν
  · simp only [if_pos h]
    exact (traceReal_continuous.comp
      ((plaquette_continuous (LatticeGap.Magnetic.embed x) μ ν).comp actual_magneticLift_continuous)).div_const _
  · simp [h]

end B7ActualOldBarePartition
