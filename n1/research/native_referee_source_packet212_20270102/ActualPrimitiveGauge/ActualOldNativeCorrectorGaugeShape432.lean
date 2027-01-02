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
theorem actualOldNativeCorrectorGaugeShape432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (U:Config n)(f:Site n→SU2)(ζ:ℂ)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativeGaugeShape432 (actualOldNativeCorrectorShape432 W L hW hL hn ζ ζ (gaugeFrame f U) U cut rm a)
      (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>f (actualOldNativeCompressionFineSite432 L hL hn j)):=by
  intro i j d
  simp only [actualOldNativeCorrectorShape432,actualOldNativeCompressionCorrector432]
  let x:=actualOldNativeCompressionFineSite432 L hL hn i
  let y:=actualOldNativeCompressionFineSite432 L hL hn j
  let route:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j d)
  let c:=actualOldNativeCellResolventFourier432 W L hW hL ζ d
    (actualOldNativeCompressionCellIndex432 L hL i) (actualOldNativeCompressionCellIndex432 L hL j)*actualOldNativeCutReadPhase432 cut (actualRouteReads x route)
  change (if endSigned x route=y then c • actualOldNativeAdjointBlock432 (signedTransport (gaugeFrame f U) x route) else 0)=
    adMatrix (f x)*(if endSigned x route=y then c • actualOldNativeAdjointBlock432 (signedTransport U x route) else 0)*adMatrix ((f y)⁻¹)
  by_cases h:endSigned x route=y
  · rw [if_pos h,if_pos h,actualOldNativeGaugeTransportBlock432,h,mul_smul_comm,smul_mul_assoc]
  · rw [if_neg h,if_neg h,mul_zero,zero_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectorGaugeShape432
