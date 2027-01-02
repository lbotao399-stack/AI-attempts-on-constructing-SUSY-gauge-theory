import ActualOldNativeGaugeShape432
import ActualOldNativeGaugeBandCappedDifference432
import ActualOldNativeFirstPathShapes432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 350000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativeSmoothGaugeShape432(L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)
    (f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativeGaugeShape432 (actualOldNativeSmoothColumnShape432 L hL hn (gaugeFrame f U) U cut rm a)
      (fun i=>f i.1) (fun j=>g j.1):=by
  intro i j p
  simp only [actualOldNativeSmoothColumnShape432,Equiv.refl_apply,actualOldNativeSmoothColorColumn432]
  let route:=actualOldNativeSmoothPathRoute432 L p
  let c:=actualOldNativeSmoothColumnScalar432 L*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)
  change (if endSigned i.1 route=fineCenter L hL hn j.1 ∧ i.2=j.2 then
    c • actualOldNativeAdjointBlock432 (signedTransport (gaugeFrame f U) i.1 route) else 0)=
    adMatrix (f i.1)*(if endSigned i.1 route=fineCenter L hL hn j.1 ∧ i.2=j.2 then
    c • actualOldNativeAdjointBlock432 (signedTransport U i.1 route) else 0)*adMatrix ((g j.1)⁻¹)
  by_cases h:endSigned i.1 route=fineCenter L hL hn j.1 ∧ i.2=j.2
  · rw [if_pos h,if_pos h,actualOldNativeGaugeTransportBlock432,h.1,hfg,mul_smul_comm,smul_mul_assoc]
  · rw [if_neg h,if_neg h,mul_zero,zero_mul]


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothGaugeShape432
