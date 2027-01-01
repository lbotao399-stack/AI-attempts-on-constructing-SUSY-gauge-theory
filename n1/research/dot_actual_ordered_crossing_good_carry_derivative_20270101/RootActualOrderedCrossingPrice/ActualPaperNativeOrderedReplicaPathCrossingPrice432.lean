import ActualPaperNativeReplicaActualReadCrossingCount432
import ActualOrderedLiftRouteCore432

/-! The actual predictor uses its own FrameOrder, not necessarily
canonical axes. Each literal monotone axis block has at most
length/L+1 active copied factors. Hence its original complete
ordered route prices only K/L+4 when length≤K, before L, retaining
all physical read occurrences and the original sign/order. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedPathStokes948
 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualPaperSignedAxisCountGeneral432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4)(d:ℤ):
    actualPaperSignedAxisCrossingCount432 L x j d≤d.natAbs/L+1:=by
  unfold actualPaperSignedAxisCrossingCount432
  split
  · exact actualPaperNegativeAxisCrossingCount432 L hL hn x j _
  · exact actualPaperPositiveAxisCrossingCount432 L hL hn x j _

theorem actualPaperOrderedReplicaCrossingCount432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(σ:FrameOrder)(d:LiftVector):
    actualPaperReplicaPathCrossingReads432 L x (actualOrderedLiftRoute σ d)≤
      (actualOrderedLiftRoute σ d).length/L+4:=by
  let p0:=axisRoute (σ 0) (d (σ 0))
  let p1:=axisRoute (σ 1) (d (σ 1))
  let p2:=axisRoute (σ 2) (d (σ 2))
  let p3:=axisRoute (σ 3) (d (σ 3))
  let x1:=endSigned x p0
  let x2:=endSigned x1 p1
  let x3:=endSigned x2 p2
  let a0:ℕ:=(d (σ 0)).natAbs
  let a1:ℕ:=(d (σ 1)).natAbs
  let a2:ℕ:=(d (σ 2)).natAbs
  let a3:ℕ:=(d (σ 3)).natAbs
  have h0:=actualPaperSignedAxisCountGeneral432 L hL hn x (σ 0) (d (σ 0))
  have h1:=actualPaperSignedAxisCountGeneral432 L hL hn x1 (σ 1) (d (σ 1))
  have h2:=actualPaperSignedAxisCountGeneral432 L hL hn x2 (σ 2) (d (σ 2))
  have h3:=actualPaperSignedAxisCountGeneral432 L hL hn x3 (σ 3) (d (σ 3))
  have he:actualPaperReplicaPathCrossingReads432 L x (actualOrderedLiftRoute σ d)=
      actualPaperSignedAxisCrossingCount432 L x (σ 0) (d (σ 0))+
      actualPaperSignedAxisCrossingCount432 L x1 (σ 1) (d (σ 1))+
      actualPaperSignedAxisCrossingCount432 L x2 (σ 2) (d (σ 2))+
      actualPaperSignedAxisCrossingCount432 L x3 (σ 3) (d (σ 3)):=by
    rw [←actualPaperReplicaAxisReadCount432,←actualPaperReplicaAxisReadCount432,
      ←actualPaperReplicaAxisReadCount432,←actualPaperReplicaAxisReadCount432]
    unfold actualPaperReplicaPathCrossingReads432 actualOrderedLiftRoute
    simp [routeReads_append,List.countP_append,endSigned_append,x1,x2,x3,p0,p1,p2,Nat.add_assoc]
  have hlen:(actualOrderedLiftRoute σ d).length=a0+a1+a2+a3:=by
    simp [actualOrderedLiftRoute,axisRoute,a0,a1,a2,a3,Nat.add_assoc]
  have hd0:=Nat.add_div_le_add_div a0 a1 L
  have hd1:=Nat.add_div_le_add_div (a0+a1) a2 L
  have hd2:=Nat.add_div_le_add_div (a0+a1+a2) a3 L
  rw [he,hlen]
  change actualPaperSignedAxisCrossingCount432 L x (σ 0) (d (σ 0))≤a0/L+1 at h0
  change actualPaperSignedAxisCrossingCount432 L x1 (σ 1) (d (σ 1))≤a1/L+1 at h1
  change actualPaperSignedAxisCrossingCount432 L x2 (σ 2) (d (σ 2))≤a2/L+1 at h2
  change actualPaperSignedAxisCrossingCount432 L x3 (σ 3) (d (σ 3))≤a3/L+1 at h3
  omega

theorem actualPaperOrderedReplicaPathChord432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(V:Config m)(x:Site n)(σ:FrameOrder)(d:LiftVector)
    (K:ℕ)(hK:(actualOrderedLiftRoute σ d).length≤K)(δ:ℝ)(hd:0≤δ)
    (hRead:∀e∈actualRouteReads x (actualOrderedLiftRoute σ d),crosses L e.1 e.2→
      chord (V (physicalParent L e.1,e.2))≤δ):
    chord (signedTransport (centeredReplica L V) x (actualOrderedLiftRoute σ d))≤
      ((K/L+4:ℕ):ℝ)*δ:=by
  refine (actualPaperReplicaPathCrossingChord432 L V x _ δ hd hRead).trans ?_
  apply mul_le_mul_of_nonneg_right _ hd
  exact_mod_cast (actualPaperOrderedReplicaCrossingCount432 L hL hn x σ d).trans
    (Nat.add_le_add_right (Nat.div_le_div_right hK) 4)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperSignedAxisCountGeneral432
#print axioms Step17Source.Occupied.Marked.actualPaperOrderedReplicaCrossingCount432
#print axioms Step17Source.Occupied.Marked.actualPaperOrderedReplicaPathChord432
