import ActualFlagshipBareP3DirectionalDerivative432
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Conversion of actual physical P3 unit-column derivatives to
the actual gauge transpose. Actual differentiability and the
directional polynomial identity are the source receipts; neither
a numerical force Ward nor a replacement matrix is assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFlagshipBarePhysicalP3ForceWard432 {Key:Type}
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (record:Key→ActualOrdinaryClassicalC3Record N)(B:FirstStationaryPotential M)
    (hDiff:
      DifferentiableAt ℝ (fun V:ActualJointTangent432 N M→ℝ=>
        actualFlagshipBareJointP3_432 steps step row data cutF record V B)
        (actualFlagshipBareStationaryTangent432 steps step B))
    (hDirectional:
      let V:=actualFlagshipBareStationaryTangent432 steps step B
      ∀u:ActualJointGaugeSite432 N→ℝ,
        HasDerivAt (fun t:ℝ=>actualFlagshipBareJointP3_432 steps step row data cutF record
          (V+t • actualOrdinaryJointRtot432 step data cutF read u) B) 0 0):
    (actualOrdinaryJointRTotMatrix432 step data cutF read)ᵀ *ᵥ
      actualFlagshipBareJointStationaryForce432 steps step row data cutF record B=0:=by
  let V:=actualFlagshipBareStationaryTangent432 steps step B
  let P:=fun X:ActualJointTangent432 N M→ℝ=>
    actualFlagshipBareJointP3_432 steps step row data cutF record X B
  let D:=fderiv ℝ P V
  let f:=actualFlagshipBareJointStationaryForce432 steps step row data cutF record B
  have hLine (w:ActualJointTangent432 N M→ℝ):
      fderiv ℝ (fun t:ℝ=>P (V+t • w)) 0 1=D w:=by
    let L:ℝ→L[ℝ](ActualJointTangent432 N M→ℝ):=
      (1:ℝ→L[ℝ]ℝ).smulRight w
    have hL:HasFDerivAt (fun t:ℝ=>V+t • w) L 0:=by
      simpa [L] using (hasFDerivAt_const (x:=0) V).add L.hasFDerivAt
    have hD:HasFDerivAt P D (V+(0:ℝ) • w):=by
      simpa [V,P,D] using hDiff.hasFDerivAt
    have hh:HasFDerivAt (fun t:ℝ=>P (V+t • w)) (D.comp L) 0:=hD.comp 0 hL
    rw [hh.fderiv]
    simp [L]
  have hf (j:ActualJointTangent432 N M):
      f j=D (actualJointPhysicalUnit432 j):=by
    unfold f actualFlagshipBareJointStationaryForce432
    exact hLine _
  have hZero (u:ActualJointGaugeSite432 N→ℝ):
      D (actualOrdinaryJointRtot432 step data cutF read u)=0:=by
    rw [←hLine]
    have hh:=hDirectional u
    rw [hh.hasFDerivAt.fderiv]
    simp
  funext j
  let w:=actualOrdinaryJointRtot432 step data cutF read (actualJointPhysicalUnit432 j)
  have hw:w=∑i:ActualJointTangent432 N M,w i • actualJointPhysicalUnit432 i:=by
    classical
    funext i
    simp [actualJointPhysicalUnit432,Finset.sum_apply]
  have hDsum:D w=∑i:ActualJointTangent432 N M,w i*f i:=by
    calc
      D w=D (∑i:ActualJointTangent432 N M,w i • actualJointPhysicalUnit432 i):=congrArg D hw
      _=∑i:ActualJointTangent432 N M,w i*f i:=by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,hf]
        rfl
  change (∑i:ActualJointTangent432 N M,
      actualOrdinaryJointRTotMatrix432 step data cutF read i j*f i)=0
  simpa [actualOrdinaryJointRTotMatrix432,w,hDsum] using hZero (actualJointPhysicalUnit432 j)

end Step17Source.Occupied.Marked
