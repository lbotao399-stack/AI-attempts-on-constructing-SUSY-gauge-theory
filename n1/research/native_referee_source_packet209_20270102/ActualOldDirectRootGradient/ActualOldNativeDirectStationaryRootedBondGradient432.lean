import ActualOldOrderedFrameRouteCertificate432
import ActualOldNativeFineCenterCore432
import ActualOldNativeFineCenterStraight432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
/-- Literal old actual full J-fold predictor root gradient, reconstructed
using the exact existing ordered frame table and actual root endpoints.
No numerical K1 is supplied here. The registered table must be the
original stationary D record, and rootSpacing is physical. -/
def actualOldNativeDirectStationaryRootedBond432(L J:ℕ)(hL:0<L)(hn:n=L*m)
    (y:Site m)(μ:Fin 4)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)
    (member:(Fin J→Fin 4→Fin L)→I)(A:Cochain n):ℝ:=
  let W:=actualOrderedFrameTable (fineCenter L hL hn y) lift σL
  let Z:=actualOrderedFrameTable (fineCenter L hL hn (advance y μ)) lift σR
  rootedBond W.site Z.site W.pair Z.pair W.weight Z.weight r0 r0 member member
    (fun _=>List.replicate L (.inl μ)) (fun _=>(1:ℝ)/(L:ℝ)^(4*J)) A

theorem actualOldNativeDirectStationaryRootedBondGradient432(L J:ℕ)(hL:0<L)(hn:n=L*m)
    (y:Site m)(μ:Fin 4)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)
    (member:(Fin J→Fin 4→Fin L)→I)(h0:lift r0=0)
    (hSpacing:endSigned (fineCenter L hL hn y) (List.replicate L (.inl μ))=
      fineCenter L hL hn (advance y μ))(φ:Site m→ℝ):
    actualOldNativeDirectStationaryRootedBond432 L J hL hn y μ lift σL σR r0 member
      (gradient (fun x=>φ (physicalParent (m:=m) L x)))=gradient φ (y,μ):=by
  let x:=fineCenter L hL hn y
  let x':=fineCenter L hL hn (advance y μ)
  let W:=actualOrderedFrameTable x lift σL
  let Z:=actualOrderedFrameTable x' lift σR
  let CW:=actualOrderedFrameRouteCertificate x lift σL
  let CZ:=actualOrderedFrameRouteCertificate x' lift σR
  change endSigned x (List.replicate L (.inl μ))=x' at hSpacing
  have hc:∀d:Fin J→Fin 4→Fin L,endSigned (W.site (member d)) (List.replicate L (.inl μ))=Z.site (member d):=by
    intro d
    change endSigned (endSigned x (canonicalRoute (lift (member d)))) (List.replicate L (.inl μ))=
      endSigned x' (canonicalRoute (lift (member d)))
    rw [←endSigned_append,←hSpacing,←endSigned_append]
    apply actualSameLiftEnd
    intro ν
    simp only [List.count_append]
    omega
  have hw:(∑d:Fin J→Fin 4→Fin L,(1:ℝ)/(L:ℝ)^(4*J))=1:=by
    have hcard:Fintype.card (Fin J→Fin 4→Fin L)=L^(4*J):=by simp [Fintype.card_pi,pow_mul]
    rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
    push_cast
    have hl:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
    field_simp
  let u:=fun x:Site n=>φ (physicalParent (m:=m) L x)
  have h:=rootedBondGradient W.site Z.site W.pair Z.pair W.weight Z.weight
    CW.weightNormalized CZ.weightNormalized CW.pairEnds CZ.pairEnds r0 r0 member member
    (fun _=>List.replicate L (.inl μ)) (fun _=>(1:ℝ)/(L:ℝ)^(4*J)) hw hc u
  change actualOldNativeDirectStationaryRootedBond432 L J hL hn y μ lift σL σR r0 member (gradient u)=
    φ (physicalParent (m:=m) L (endSigned x' (canonicalRoute (lift r0))))-
      φ (physicalParent (m:=m) L (endSigned x (canonicalRoute (lift r0)))) at h
  rw [h0,show canonicalRoute 0=[] by simp [canonicalRoute,axisRoute]] at h
  dsimp only [endSigned,x,x',u] at h
  rw [fineCenterParent,fineCenterParent] at h
  exact h
theorem actualOldNativeDirectStationaryRootedBondPhysicalGradient432(L J:ℕ)(hL:0<L)(hn:n=L*m)
    (y:Site m)(μ:Fin 4)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)
    (member:(Fin J→Fin 4→Fin L)→I)(h0:lift r0=0)(φ:Site m→ℝ):
    actualOldNativeDirectStationaryRootedBond432 L J hL hn y μ lift σL σR r0 member
      (gradient (fun x=>φ (physicalParent (m:=m) L x)))=gradient φ (y,μ):=
  actualOldNativeDirectStationaryRootedBondGradient432 L J hL hn y μ lift σL σR r0 member h0
    (actualOldNativeFineCenterStraight432 L hL hn y μ) φ

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectStationaryRootedBondGradient432

#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectStationaryRootedBondPhysicalGradient432
