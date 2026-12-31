import ActualFlagshipBarePhysicalP2Stationarity432
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Literal actual uncut physical quadratic stationary derivative,
not only a normal equation. One prescribed coarse load in the
actual same positive rows, actual arbitrary physical real test. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipBareUncutP2432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (B:FirstStationaryPotential M)(V:ActualJointTangent432 N M→ℝ):ℝ:=
  (1/2:ℝ)*∑r:ActualJointPositiveRow432 N M,
    (actualFlagshipBareJointPositiveRow432 steps step row data cutF read V r-
      actualFlagshipBarePhysicalNoiseLoad432 step B r)^2

theorem actualFlagshipBareUncutP2Directional432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ':0<step.J)(hκ':0<step.κ)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (B:FirstStationaryPotential M)(W:ActualJointTangent432 N M→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let V:=actualFlagshipBareStationaryTangent432 steps step B
    HasDerivAt (fun t:ℝ=>actualFlagshipBareUncutP2432 steps step row data cutF read B
      (fun i=>V i+t*W i)) 0 0:=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let V:=actualFlagshipBareStationaryTangent432 steps step B
  let L:=actualFlagshipBareJointPhysicalColumns432 steps step row data cutF read
  let R:=actualFlagshipBareJointPositiveRow432 steps step row data cutF read
  let load:=actualFlagshipBarePhysicalNoiseLoad432 (N:=N) step B
  have hAbs:=actualFlagshipBareEllCoverAbsFromHistory432 J steps hA hJ κmin hmin hκ row hRow
  have hlin(t:ℝ)(r:ActualJointPositiveRow432 N M):
      R (fun i=>V i+t*W i) r=R V r+t*R W r:=by
    have hcol(X:ActualJointTangent432 N M→ℝ):L.mulVec X=R X:=
      actualFlagshipBareJointColumnsMulVec432 steps step row hAbs hNM cutC cutF lift r0 σ hcover read X
    rw [←hcol]
    change L.mulVec (fun i=>V i+t*W i) r=_
    rw [show L.mulVec (fun i=>V i+t*W i) r=L.mulVec V r+t*L.mulVec W r from by
      unfold Matrix.mulVec dotProduct
      simp only [mul_add,Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring]
    rw [hcol V,hcol W]
  have hstat:(∑r:ActualJointPositiveRow432 N M,R W r*(R V r-load r))=0:=
    actualFlagshipBareStationaryAllRealTests432 J steps hA hJ κmin hmin hκ row hRow
      step hNM hL' hOdd' hJ' hκ' cutC cutF lift r0 σ hcover read B W
  let C:=actualFlagshipBareUncutP2432 steps step row data cutF read B V
  let D:ℝ:=(1/2:ℝ)*∑r:ActualJointPositiveRow432 N M,(R W r)^2
  have hcurve:(fun t:ℝ=>actualFlagshipBareUncutP2432 steps step row data cutF read B
      (fun i=>V i+t*W i))=fun t=>C+t^2*D:=by
    funext t
    unfold actualFlagshipBareUncutP2432 C D
    change (1/2:ℝ)*(∑r:ActualJointPositiveRow432 N M,(R (fun i=>V i+t*W i) r-load r)^2)=_
    simp_rw [hlin]
    have he:(∑r:ActualJointPositiveRow432 N M,(R V r+t*R W r-load r)^2)=
        (∑r:ActualJointPositiveRow432 N M,(R V r-load r)^2)+2*t*
        (∑r:ActualJointPositiveRow432 N M,R W r*(R V r-load r))+
        t^2*(∑r:ActualJointPositiveRow432 N M,(R W r)^2):=by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [he,hstat]
    ring
  change HasDerivAt _ 0 0
  rw [hcurve]
  convert (hasDerivAt_const 0 C).add (((hasDerivAt_id 0).pow 2).mul_const D) using 1 <;> norm_num

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareUncutP2Directional432
