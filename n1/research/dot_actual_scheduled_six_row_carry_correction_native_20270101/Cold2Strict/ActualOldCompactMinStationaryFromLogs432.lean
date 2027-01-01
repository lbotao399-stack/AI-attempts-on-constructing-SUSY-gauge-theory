import ActualOldCompactFrameAnalyticCost432
import ActualOldFrameYGauge432
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Genuine actual original compact minimizing field written
in actual mean-zero log coordinates gives the actual completed
stationarity equation. No abstract stationary fit. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactMinStationaryFromLogs432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)
    (hmin:∀h:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h)
    (hzero:∀c:Fin 3,∑i:I,z (i,c)=0):
    actualFrameY U (actualOrderedFrameTable r lift σ) 0 z=0:=by
  let W:=actualOrderedFrameTable r lift σ
  have hreal:∀z':FrameVec I,actualFrameObjective U W 0 z≤actualFrameObjective U W 0 z':=by
    intro z'
    rw [actualOldOrderedCompactAnalyticCost432,actualOldOrderedCompactAnalyticCost432]
    exact mul_le_mul_of_nonneg_left (hmin _) (by positivity)
  have hloc:IsLocalMin (fun z'=>actualFrameObjective U W 0 z') z:=
    Filter.Eventually.of_forall hreal
  have hg:=hloc.fderiv_eq_zero
  have hg0:actualFrameGradient U W 0 z=0:=by
    funext p
    simp [actualFrameGradient,hg]
  have hm:frameMeanMatrix *ᵥ z=0:=by
    funext p
    simp [actualOldFrameMeanMatrixRead432,hzero]
  have hp:frameP *ᵥ z=z:=by
    rw [frameP_eq,Matrix.sub_mulVec,Matrix.one_mulVec,hm,sub_zero]
  unfold actualFrameY
  rw [hp,hg0,Matrix.mulVec_zero,smul_zero,Matrix.sub_mulVec,Matrix.one_mulVec,hp,sub_self,add_zero]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactMinStationaryFromLogs432
