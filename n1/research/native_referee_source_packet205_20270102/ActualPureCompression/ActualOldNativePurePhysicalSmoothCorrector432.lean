import ActualOldNativeFirstW1CorrectorCoarsePurePrice432
import ActualOldNativeFirstPathShapes432
import ActualOldNativePureScalarShape432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

theorem actualOldNativeFlatGaugeIdentity432:
    gaugeFrame (fun _:Site n=>(1:SU2)) (fun _=>1)=(fun _=>1):=by
  funext e;simp [gaugeFrame]

theorem actualOldNativePureSmoothPhysicalShape432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativePureScalarShape432
      (actualOldNativeSmoothColumnShape432 L hL hn (gaugeFrame f (fun _=>1)) (fun _=>1) cut rm a)
      (fun i=>f i.1) (fun j=>g j.1):=by
  intro i j p
  let route:=actualOldNativeSmoothPathRoute432 L p
  let c:=actualOldNativeSmoothColumnScalar432 L*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)
  change ∃z:ℂ,
    (if endSigned i.1 route=fineCenter L hL hn j.1 ∧ i.2=j.2 then
      c • actualOldNativeAdjointBlock432 (signedTransport (gaugeFrame f (fun _=>1)) i.1 route) else 0)=_ ∧
    (if endSigned i.1 route=fineCenter L hL hn j.1 ∧ i.2=j.2 then
      c • actualOldNativeAdjointBlock432 (signedTransport (fun _=>1) i.1 route) else 0)=_
  by_cases h:endSigned i.1 route=fineCenter L hL hn j.1 ∧ i.2=j.2
  · rw [if_pos h,if_pos h,actualOldNativePureGaugePath432,h.1,hfg]
    refine ⟨c,rfl,?_⟩
    rw [←actualOldNativeFlatGaugeIdentity432,actualOldNativePureGaugePath432]
    simp only [inv_one,mul_one]
    change c • adMatrix (1:SU2)=_
    rw [adjoint_one]
  · exact ⟨0,by simp [h],by simp [h]⟩

theorem actualOldNativePureCorrectorPhysicalShape432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (f:Site n→SU2)(ζ:ℂ)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativePureScalarShape432
      (actualOldNativeCorrectorShape432 W L hW hL hn ζ ζ (gaugeFrame f (fun _=>1)) (fun _=>1) cut rm a)
      (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i)):=by
  intro i j d
  let x:=actualOldNativeCompressionFineSite432 L hL hn i
  let y:=actualOldNativeCompressionFineSite432 L hL hn j
  let route:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j d)
  let c:=actualOldNativeCellResolventFourier432 W L hW hL ζ d
      (actualOldNativeCompressionCellIndex432 L hL i) (actualOldNativeCompressionCellIndex432 L hL j)*
    actualOldNativeCutReadPhase432 cut (actualRouteReads x route)
  change ∃z:ℂ,
    (if endSigned x route=y then c • actualOldNativeAdjointBlock432
      (signedTransport (gaugeFrame f (fun _=>1)) x route) else 0)=_ ∧
    (if endSigned x route=y then c • actualOldNativeAdjointBlock432
      (signedTransport (fun _=>1) x route) else 0)=_
  by_cases h:endSigned x route=y
  · rw [if_pos h,if_pos h,actualOldNativePureGaugePath432,h]
    refine ⟨c,rfl,?_⟩
    rw [←actualOldNativeFlatGaugeIdentity432,actualOldNativePureGaugePath432]
    simp only [inv_one,mul_one]
    change c • adMatrix (1:SU2)=_
    rw [adjoint_one]
  · exact ⟨0,by simp [h],by simp [h]⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePureSmoothPhysicalShape432
#print axioms Step17Source.Occupied.Marked.actualOldNativePureCorrectorPhysicalShape432
