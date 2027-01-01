import ActualOldNativePauliHaarMeasureRebind432
import ActualOldCompactGivenMinSameRaw432
/-! Actual native positive hemisphere Pauli chart inverse, directly
from the original compact logarithm and frame-exp theorem.
Same matrix group and true native angle, including identity. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
theorem actualOldNativeAngleSmallHemisphere432(u:SU2)(h:angle u<Real.pi/2):
    u∈actualOldNativePauliHemisphere432∧chord u<2:=by
  have h0:0≤angle u:=Real.arccos_nonneg _
  have hp:0<Real.cos (angle u):=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h⟩
  rw [nativeAngleCos] at hp
  refine ⟨hp,?_⟩
  have hc:=chord_sq u
  have hn:0≤chord u:=Real.sqrt_nonneg _
  by_contra hn2
  have hge:2≤chord u:=le_of_not_gt hn2
  nlinarith [sq_nonneg (chord u-2)]
theorem actualOldNativeCompactLogPauliExact432(u:SU2)(h:angle u<Real.pi/2):
    actualOldNativePauliLog432 u=actualOldCompactLogVector432 u:=by
  have hc:chord u<2:=(actualOldNativeAngleSmallHemisphere432 u h).2
  have hr:actualOldNativePauliRadius432 (actualOldCompactLogVector432 u)=angle u:=by
    unfold actualOldNativePauliRadius432
    rw [actualOldCompactLogVectorSq432 u hc,Real.sqrt_sq (show 0≤angle u from Real.arccos_nonneg _)]
  have he:=actualOldNativePauliLogFrame432 (actualOldCompactLogVector432 u) (hr.trans_lt h)
  rw [actualOldCompactLogExp432 u hc] at he
  exact he
theorem actualOldNativePauliLogInBall432(u:SU2)(hu:u∈actualOldNativePauliHemisphere432):
    actualOldNativePauliLog432 u∈lieOpenBall:=by
  have h:angle u<Real.pi/2:=Real.arccos_lt_pi_div_two.mpr hu
  have hc:chord u<2:=(actualOldNativeAngleSmallHemisphere432 u h).2
  rw [actualOldNativeCompactLogPauliExact432 u h]
  change pauliRadius (actualOldCompactLogVector432 u)<Real.pi/2
  rw [←actualOldNativePauliRadiusRebind432]
  unfold actualOldNativePauliRadius432
  rw [actualOldCompactLogVectorSq432 u hc,Real.sqrt_sq (show 0≤angle u from Real.arccos_nonneg _)]
  exact h
theorem actualOldNativePauliFrameLog432(u:SU2)(hu:u∈actualOldNativePauliHemisphere432):
    actualFrameExpGroup (actualOldNativePauliLog432 u)=u:=by
  have h:angle u<Real.pi/2:=Real.arccos_lt_pi_div_two.mpr hu
  rw [actualOldNativeCompactLogPauliExact432 u h]
  exact actualOldCompactLogExp432 u (actualOldNativeAngleSmallHemisphere432 u h).2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompactLogPauliExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativePauliLogInBall432
#print axioms Step17Source.Occupied.Marked.actualOldNativePauliFrameLog432
