import ActualOldNativeFirstW1CoarseBandPureWeak432
import ActualOldNativeFirstPathShapes432
import ActualOldNativePureScalarShape432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}
theorem actualOldNativeBandTransportPureScalar432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (g:Site n→SU2)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativePureScalarShape432
      (actualOldNativeBandTransportShape432 F F (gaugeFrame g (fun _=>1)) (fun _=>1) cut rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
  intro i j p
  let route:=actualOldNativeBandRoute432 p
  let c:=F p.1 i.2 j.2/24*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)
  change ∃z:ℂ,(if endSigned i.1 route=j.1 then c • actualOldNativeAdjointBlock432
      (signedTransport (gaugeFrame g (fun _=>1)) i.1 route) else 0)=_ ∧
    (if endSigned i.1 route=j.1 then c • actualOldNativeAdjointBlock432
      (signedTransport (fun _=>1) i.1 route) else 0)=_
  by_cases h:endSigned i.1 route=j.1
  · rw [if_pos h,if_pos h,actualOldNativePureGaugePath432,h,actualOldNativeIdentityTransport432]
    refine ⟨c,rfl,?_⟩
    change c • adMatrix (1:SU2)=_
    rw [adjoint_one]
  · exact ⟨0,by simp [h],by simp [h]⟩

theorem actualOldNativeBandErrorPureScalar432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (g:Site n→SU2)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativePureScalarShape432
      (actualOldNativeBandErrorShape432 F F (gaugeFrame g (fun _=>1)) (fun _=>1) cut η K rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
  intro i j p
  refine ⟨0,?_,?_⟩
  · rw [actualOldNativePureBandErrorZero432,zero_smul]
  · change (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a).coeff i j p=_
    have he:gaugeFrame (fun _:Site n=>(1:SU2)) (fun _=>1)=(fun _=>1):=by funext e;simp [gaugeFrame]
    rw [←he,actualOldNativePureBandErrorZero432,zero_smul]

theorem actualOldNativeBandProjectionPureScalar432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (g:Site n→SU2)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativePureScalarShape432
      (actualOldNativeBandProjectionShape432 F F (gaugeFrame g (fun _=>1)) (fun _=>1) cut η K rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
  unfold actualOldNativeBandProjectionShape432
  apply ActualOldNativePureScalarShape432.scale
  apply ActualOldNativePureScalarShape432.add (ActualOldNativePureScalarShape432.one _)
  apply ActualOldNativePureScalarShape432.mul (actualOldNativeBandTransportPureScalar432 F g cut rm stride a)
  apply ActualOldNativePureScalarShape432.series
  intro k
  exact (actualOldNativeBandErrorPureScalar432 F g cut η K rm stride a).pow k
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandProjectionPureScalar432
