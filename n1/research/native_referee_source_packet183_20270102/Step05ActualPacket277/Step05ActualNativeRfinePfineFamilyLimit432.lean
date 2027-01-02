import Step05ActualNativeRfinePfineLocal432
import Step05ActualNativeJointLiftedCell432
import Step05ActualNativeLiftedCoordinateListBound432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Topology
open Filter
def rawTopNativeRfinePfineFamily432(step:ActualOrdinaryHistoryStep)(n:ℕ):
    Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ:=
  (rawTopOriginalRfine432 (rawTopNativeExpandFine432 step n))ᵀ*
    rawTopOriginalPfine432 (rawTopNativeExpandFine432 step n) (rawTopNativeExpandCoarse432 n)

theorem rawTopNativeRfinePfineExpandingCauchy432(step:ActualOrdinaryHistoryStep)
    (x y:LiftVector)(r:MidResidue step.L)(s:RawTopBlochSlot432 step.L)(c d:Fin 3):
    CauchySeq (rawTopNativeGaugeJointExpandEntry432 step (rawTopNativeRfinePfineFamily432 step) x y r s c d):=by
  classical
  let X:=rawTopNativeGaugeLiftedCellCoord432 step.L x r
  cases s with
  | inr s=>
    cases s
    have he(n:ℕ):rawTopNativeGaugeJointExpandEntry432 step (rawTopNativeRfinePfineFamily432 step) x y r (.inr ()) c d n=0:=by
      unfold rawTopNativeGaugeJointExpandEntry432 rawTopNativeRfinePfineFamily432
      rw [rawTopNativeJointExpandFrameCellLift432,rawTopNativeRfinePfineEntry432]
    have hfun:rawTopNativeGaugeJointExpandEntry432 step (rawTopNativeRfinePfineFamily432 step) x y r (.inr ()) c d=(fun _:ℕ=>0):=funext he
    rw [hfun]
    exact cauchySeq_const 0
  | inl s=>
    rcases s with ⟨s,j⟩
    let Y:=rawTopNativeGaugeLiftedCellCoord432 step.L y s
    let Z:=rawTopNativeLiftedStepEnd432 Y (.inl j)
    obtain ⟨P,hP⟩:=rawTopNativeLiftedCoordinateListBound432 [X,Y,Z]
    have hX:=hP X (by simp)
    have hY:=hP Y (by simp)
    have hZ:=hP Z (by simp)
    have he(n:ℕ)(hn:2*P≤n):
        rawTopNativeGaugeJointExpandEntry432 step (rawTopNativeRfinePfineFamily432 step) x y r (.inl (s,j)) c d n=
        if d=c then (if Y=X then 1 else 0)-(if Z=X then 1 else 0) else 0:=by
      let N:=rawTopNativeExpandFine432 step n
      letI:NeZero N.val:=⟨N.ne_zero⟩
      have hN:2*P<N.val:=by change 2*P<step.L*(n+1);have:=step.hL;nlinarith
      unfold rawTopNativeGaugeJointExpandEntry432 rawTopNativeRfinePfineFamily432
      rw [rawTopNativeJointExpandFineCellLift432,rawTopNativeGaugeExpandCellLift432,rawTopNativeRfinePfineEntry432]
      exact rawTopNativeRfineLiftedEntry432 N P hN Y X j d c hY hX hZ
    rw [Metric.cauchySeq_iff]
    intro ε hε
    exact ⟨2*P,fun u hu v hv=>by rw [he u hu,he v hv,dist_self];exact hε⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRfinePfineExpandingCauchy432
