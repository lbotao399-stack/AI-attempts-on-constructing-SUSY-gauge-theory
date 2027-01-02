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
set_option maxHeartbeats 500000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativeBandTransportGaugeShape432(F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config n)
    (g:Site n→SU2)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeGaugeShape432 (actualOldNativeBandTransportShape432 F F (gaugeFrame g U) U cut rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
  intro i j p
  simp only [actualOldNativeBandTransportShape432,actualOldNativeBandTransport432]
  let route:=actualOldNativeBandRoute432 p
  let c:=F p.1 i.2 j.2/24*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)
  change (if endSigned i.1 route=j.1 then c • actualOldNativeAdjointBlock432 (signedTransport (gaugeFrame g U) i.1 route) else 0)=
    adMatrix (g i.1)*(if endSigned i.1 route=j.1 then c • actualOldNativeAdjointBlock432 (signedTransport U i.1 route) else 0)*adMatrix ((g j.1)⁻¹)
  by_cases h:endSigned i.1 route=j.1
  · rw [if_pos h,if_pos h,actualOldNativeGaugeTransportBlock432,h,mul_smul_comm,smul_mul_assoc]
  · rw [if_neg h,if_neg h,mul_zero,zero_mul]

theorem actualOldNativeBandErrorGaugeShape432(F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config n)
    (g:Site n→SU2)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeGaugeShape432 (actualOldNativeBandErrorShape432 F F (gaugeFrame g U) U cut η K rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
  intro i j p
  simp only [actualOldNativeBandErrorShape432,actualOldNativeBandError432]
  let route:=actualOldNativeBandJoinedRoute432 p.1
  let c:=F p.1.1.1 i.2 p.2*F p.1.2.1 p.2 j.2/(24:ℂ)^2*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)
  change (if endSigned i.1 route=j.1 then c • actualOldNativeBandCappedDifference432 (gaugeFrame g U) i.1 η K p.1 else 0)=
    adMatrix (g i.1)*(if endSigned i.1 route=j.1 then c • actualOldNativeBandCappedDifference432 U i.1 η K p.1 else 0)*adMatrix ((g j.1)⁻¹)
  by_cases h:endSigned i.1 route=j.1
  · rw [if_pos h,if_pos h,actualOldNativeGaugeBandCappedDifference432]
    change c • (adMatrix (g i.1)*actualOldNativeBandCappedDifference432 U i.1 η K p.1*adMatrix ((g (endSigned i.1 route))⁻¹))=_
    rw [h,mul_smul_comm,smul_mul_assoc]
  · rw [if_neg h,if_neg h,mul_zero,zero_mul]
theorem actualOldNativeBandProjectionGaugeShape432(F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config n)
    (g:Site n→SU2)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeGaugeShape432 (actualOldNativeBandProjectionShape432 F F (gaugeFrame g U) U cut η K rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
  unfold actualOldNativeBandProjectionShape432
  apply ActualOldNativeGaugeShape432.scale
  apply ActualOldNativeGaugeShape432.add (ActualOldNativeGaugeShape432.one _)
  apply ActualOldNativeGaugeShape432.mul (actualOldNativeBandTransportGaugeShape432 F U g cut rm stride a)
  apply ActualOldNativeGaugeShape432.series
  intro k
  exact (actualOldNativeBandErrorGaugeShape432 F U g cut η K rm stride a).pow k


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandProjectionGaugeShape432
