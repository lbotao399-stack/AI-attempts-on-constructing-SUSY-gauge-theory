import ActualOldNativePathPositiveChord432
import ActualOldNativeCenteredForestCoordinateCore432

/-! Actual nonlinear positive route read reentry to the same
lifted rectangle occurrence polynomial used in the previous
numerical incidence proof. Native physical periodic evaluation
is after membership and stored predecessor computation.
Source-only. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualOldFramePatchOffset432(p:ℕ)(a:ActualStationaryRectPoint432 p):LiftVector:=
  fun i=>((a i).val:ℤ)-(((p-1)/2:ℕ):ℤ)
def actualOldFramePatchSite432(root:Site n)(p:ℕ)(a:ActualStationaryRectPoint432 p):Site n:=
  endSigned root (canonicalRoute (actualOldFramePatchOffset432 p a))
def actualOldFramePatchPath432(p:ℕ)(o:FrameOrder)(a b:ActualStationaryRectPoint432 p):List Step:=
  actualOrderedLiftRoute o (actualOldFramePatchOffset432 p b-actualOldFramePatchOffset432 p a)
def actualRectRelativeLift432 (n R:ℕ)(a:ActualStationaryRectPoint432 n):LiftVector:=
  fun i=>((a i).val:ℤ)-R

def actualRectPrefixPoint432 (n:ℕ)(π:FrameOrder)(a b:ActualStationaryRectPoint432 n)
    (i:Fin 4):ActualStationaryRectPoint432 n:=
  actualOrderedRectSegmentEdge432 n π i a b (a i)

theorem actualRectStoredAxisCoord432 (n:ℕ)(a b:ActualStationaryRectPoint432 n)(i:Fin 4)
    (k:ActualRectAxisOccurrence432 n a b i):
    ((actualRectAxisStoredIndex432 n a b i k).val:ℤ)=
      (a i).val+(if actualRectAxisDifference432 n a b i<0 then -((k.val:ℤ)+1) else k.val):=by
  unfold actualRectAxisStoredIndex432
  by_cases h:actualRectAxisDifference432 n a b i<0
  · simp only [dif_pos h,if_true]
    have hk:=k.isLt
    have ht:(actualRectAxisDifference432 n a b i).natAbs=(a i).val-(b i).val:=by
      unfold actualRectAxisDifference432 at *
      omega
    have hk0:=Nat.lt_of_lt_of_eq hk ht
    omega
  · simp [h]

/-- True relative lifted point in the centered rectangle. -/
theorem actualOldNativeRectSiteCoord432(root:Site n)(p:ℕ)(a:ActualStationaryRectPoint432 p)(j:Fin 4):
    actualOldNativeCoord432 (actualOldFramePatchSite432 root p a) j=
      actualOldNativeCoord432 root j+(actualRectRelativeLift432 p ((p-1)/2) a j:ZMod n):=by
  unfold actualOldFramePatchSite432
  rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
  rfl

/-- Each axial segment prefix starts at the unique lifted
point with earlier coordinates from b and later from a. -/
def actualOldRectPrefixRoute432(p:ℕ)(o:FrameOrder)(a b:ActualStationaryRectPoint432 p)
    (t:Fin 4):List Step:=
  (if 0<t then axisRoute (o 0) (actualRectAxisDifference432 p a b (o 0)) else [])++
  (if 1<t then axisRoute (o 1) (actualRectAxisDifference432 p a b (o 1)) else [])++
  (if 2<t then axisRoute (o 2) (actualRectAxisDifference432 p a b (o 2)) else [])

theorem actualOldRectPrefixNativeRead432(root:Site n)(p:ℕ)(o:FrameOrder)
    (a b:ActualStationaryRectPoint432 p)(t:Fin 4):
    endSigned (actualOldFramePatchSite432 root p a) (actualOldRectPrefixRoute432 p o a b t)=
      actualOldFramePatchSite432 root p (actualRectPrefixPoint432 p o a b (o t)):=by
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 (endSigned _ _) j=actualOldNativeCoord432 _ j
  rw [actualOldNativeCoordEndSigned432,actualOldNativeRectSiteCoord432,actualOldNativeRectSiteCoord432]
  have hj:=o.apply_symm_apply j
  obtain ⟨k,hk⟩:=o.surjective j
  subst j
  fin_cases t <;> fin_cases k <;>
    simp [actualOldRectPrefixRoute432,actualRectPrefixPoint432,actualOrderedRectSegmentEdge432,
      signedNet_append,axisRoute_net,actualRectRelativeLift432,actualRectAxisDifference432] <;>
    (try simp [signedNet]) <;> push_cast <;> ring

/-- Stored predecessor formula for each numbered positive or
negative ordinal, reentered into the exact physical site. -/
theorem actualOldRectAxisNativeStoredRead432(root:Site n)(p:ℕ)(o:FrameOrder)
    (a b:ActualStationaryRectPoint432 p)(i:Fin 4)(k:ActualRectAxisOccurrence432 p a b i):
    let x:=actualOldFramePatchSite432 root p (actualRectPrefixPoint432 p o a b i)
    (if actualRectAxisDifference432 p a b i<0 then
      retreat (endSigned x (List.replicate k.val (.inr i))) i
    else endSigned x (List.replicate k.val (.inl i)))=
      actualOldFramePatchSite432 root p (actualRectAxisStoredEdge432 p o a b i k):=by
  dsimp only
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 _ j=actualOldNativeCoord432 _ j
  by_cases hh:actualRectAxisDifference432 p a b i<0
  · simp only [hh,if_true,actualOldNativeCoordRetreat432,actualOldNativeCoordEndSigned432,
      actualOldNativeRectSiteCoord432]
    by_cases h:j=i
    · subst j
      have hcoord:=actualRectStoredAxisCoord432 p a b i k
      simp [hh,actualRectAxisStoredEdge432,actualRectPrefixPoint432,actualRectRelativeLift432,
        actualOrderedRectSegmentEdge432,signedNet,stepCount_replicate] at hcoord ⊢
      have hhcast:=congrArg (fun z:ℤ=>(z:ZMod n)) hcoord
      push_cast at hhcast ⊢
      linear_combination -hhcast
    · simp [h,Ne.symm h,actualRectAxisStoredEdge432,actualRectPrefixPoint432,actualRectRelativeLift432,
        actualOrderedRectSegmentEdge432,signedNet,stepCount_replicate]
  · simp only [hh,if_false,actualOldNativeCoordEndSigned432,actualOldNativeRectSiteCoord432]
    by_cases h:j=i
    · subst j
      have hcoord:=actualRectStoredAxisCoord432 p a b i k
      simp [hh,actualRectAxisStoredEdge432,actualRectPrefixPoint432,actualRectRelativeLift432,
        actualOrderedRectSegmentEdge432,signedNet,stepCount_replicate] at hcoord ⊢
      have hhcast:=congrArg (fun z:ℤ=>(z:ZMod n)) hcoord
      push_cast at hhcast ⊢
      linear_combination -hhcast
    · simp [h,Ne.symm h,actualRectAxisStoredEdge432,actualRectPrefixPoint432,actualRectRelativeLift432,
        actualOrderedRectSegmentEdge432,signedNet,stepCount_replicate]

/-- Full actual all-order monotone pair route is evaluated on
the true stored physical rectangle occurrence sum. -/
theorem actualOldNativeRectPairRoutePrice432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (a b:ActualStationaryRectPoint432 p):
    actualOldRoutePositiveChord432 U (actualOldFramePatchSite432 root p a)
      (actualOldFramePatchPath432 p o a b)=
      actualOldRectPairPositivePrice432 p o a b (fun x i=>chord (U (actualOldFramePatchSite432 root p x,i))):=by
  have hd:actualOldFramePatchOffset432 p b-actualOldFramePatchOffset432 p a=
      actualRectAxisDifference432 p a b:=by
    funext j;unfold actualOldFramePatchOffset432 actualRectAxisDifference432; simp only [Pi.sub_apply];ring
  unfold actualOldFramePatchPath432
  rw [hd]
  unfold actualOrderedLiftRoute
  simp only [actualOldRoutePositiveChordAppend432,←endSigned_append]
  have h0:=actualOldRectPrefixNativeRead432 root p o a b 0
  have h1:=actualOldRectPrefixNativeRead432 root p o a b 1
  have h2:=actualOldRectPrefixNativeRead432 root p o a b 2
  have h3:=actualOldRectPrefixNativeRead432 root p o a b 3
  simp [actualOldRectPrefixRoute432,endSigned] at h0 h1 h2 h3
  rw [←List.append_assoc] at h3
  rw [h3,h2,h1,h0]
  simp only [actualOldAxisPositiveChordRead432]
  simp_rw [actualOldRectAxisNativeStoredRead432]
  unfold actualOldRectPairPositivePrice432
  rw [←o.sum_comp]
  simp [Fin.sum_univ_four,add_assoc]
  · simp

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldNativeRectPairRoutePrice432
