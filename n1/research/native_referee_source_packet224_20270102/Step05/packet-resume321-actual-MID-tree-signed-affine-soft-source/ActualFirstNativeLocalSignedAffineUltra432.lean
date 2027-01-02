import ActualFirstNativeLocalAffineCoverUltra432
import ActualFirstNativeSignedHardUltra432

/-! Actual signed native local affine reads: the same constructed raw
hard field, actual signed MID stored predecessor, no separate affine fit.
The literal sign permutation is carried onto the skew tensor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualFirstAffineSign432(h:ActualFirstSignedChannel432)(i:Fin 4):ℤ:=if h.2 i then 1 else -1

def actualFirstAffineSignedLift432(h:ActualFirstSignedChannel432)(y:LiftVector):LiftVector:=
  fun j=>actualFirstAffineSign432 h (h.1.symm j)*y (h.1.symm j)

def actualFirstAffineSignedStoredLift432(h:ActualFirstSignedChannel432)(y:LiftVector)(i:Fin 4):LiftVector:=
  fun j=>actualFirstAffineSignedLift432 h y j-if h.2 i then 0 else firstLiftedAxis432 (h.1 i) j

def actualFirstAffineSignedTensor432(h:ActualFirstSignedChannel432)(b:Fin 4→Fin 4→ℝ):Fin 4→Fin 4→ℝ:=
  fun i j=>(actualFirstAffineSign432 h i:ℝ)*(actualFirstAffineSign432 h j:ℝ)*b (h.1 i) (h.1 j)

theorem actualFirstAffinePeriodizeEnd432(y:LiftVector):
    endSigned (rawTopNativePeriodizeLiftSite432 (n:=n) 0) (canonicalRoute y)=rawTopNativePeriodizeLiftSite432 (n:=n) y:=by
  have h:actualA0OriginalNativeSiteCoord432 (endSigned (rawTopNativePeriodizeLiftSite432 (n:=n) 0) (canonicalRoute y))=
      actualA0OriginalNativeSiteCoord432 (rawTopNativePeriodizeLiftSite432 (n:=n) y):=by
    funext j
    rw [actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net]
    simp [rawTopNativePeriodizeLiftSite432,actualA0OriginalNativeCoordSite432]
  simpa only [actualA0OriginalNativeSiteCoordInv432] using congrArg actualA0OriginalNativeSiteOfCoord432 h

theorem actualFirstAffineSignedNativeSite432(h:ActualFirstSignedChannel432)(y:LiftVector):
    actualOldNativeSignedPhysicalSite432 h (rawTopNativePeriodizeLiftSite432 (n:=n) y)=
      rawTopNativePeriodizeLiftSite432 (n:=n) (actualFirstAffineSignedLift432 h y):=by
  have hTo(v:LiftVector)(k:Fin 4):toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) v) k=(v k:ZMod n):=by
    change ((coord (rawTopNativePeriodizeLiftSite432 (n:=n) v) k).val:ZMod n)=_
    rw [←finEquiv_cast]
    exact congrFun (actualA0OriginalNativeCoordSite432 (fun j=>(v j:ZMod n))) k
  apply siteCoordInjective
  intro j
  unfold actualOldNativeSignedPhysicalSite432
  rw [fromNativeSiteCoord]
  change (if h.2 (h.1.symm j) then toNativeSite (rawTopNativePeriodizeLiftSite432 y) (h.1.symm j)
    else -toNativeSite (rawTopNativePeriodizeLiftSite432 y) (h.1.symm j))=
    toNativeSite (rawTopNativePeriodizeLiftSite432 (actualFirstAffineSignedLift432 h y)) j
  rw [hTo,hTo]
  unfold actualFirstAffineSignedLift432 actualFirstAffineSign432
  cases hs:h.2 (h.1.symm j) <;> simp [hs]

theorem actualFirstAffineSignedNativeStored432(h:ActualFirstSignedChannel432)(y:LiftVector)(i:Fin 4):
    actualOldNativeSignedPhysicalStored432 h (rawTopNativePeriodizeLiftSite432 (n:=n) y,i)=
      (rawTopNativePeriodizeLiftSite432 (n:=n) (actualFirstAffineSignedStoredLift432 h y i),h.1 i):=by
  unfold actualOldNativeSignedPhysicalStored432
  dsimp only
  rw [actualFirstAffineSignedNativeSite432]
  cases hs:h.2 i
  · simp only [hs,Bool.false_eq_true,if_false]
    congr 1
    rw [←actualFirstAffinePeriodizeEnd432 (actualFirstAffineSignedLift432 h y),
      ←actualFirstAffinePeriodizeEnd432 (actualFirstAffineSignedStoredLift432 h y i)]
    have he:=actualSameLiftEnd (rawTopNativePeriodizeLiftSite432 (n:=n) 0) _ _
      (actualCanonicalAppendStepSameLift432 (actualFirstAffineSignedLift432 h y) (.inr (h.1 i)))
    rw [endSigned_append] at he
    change retreat (endSigned (rawTopNativePeriodizeLiftSite432 (n:=n) 0) (canonicalRoute (actualFirstAffineSignedLift432 h y))) (h.1 i)=_ at he
    have hh:(fun j=>actualFirstAffineSignedLift432 h y j+actualSignedStepLift432 (.inr (h.1 i)) j)=
        actualFirstAffineSignedStoredLift432 h y i:=by
      funext j
      by_cases hj:j=h.1 i <;> simp [actualFirstAffineSignedStoredLift432,hs,actualSignedStepLift432,firstLiftedAxis432,Pi.single_apply,hj] <;> ring
    rw [hh] at he
    exact he
  · simp only [hs,if_true]
    congr 1
    apply congrArg (rawTopNativePeriodizeLiftSite432 (n:=n))
    funext j
    simp [actualFirstAffineSignedStoredLift432,hs]

theorem actualFirstAffineSignedBounds432(h:ActualFirstSignedChannel432)(y:LiftVector)(i:Fin 4)(P:ℕ)
    (hy:∀j,|y j|≤(P:ℤ)):
    ∀j,|actualFirstAffineSignedStoredLift432 h y i j|≤((P+1:ℕ):ℤ):=by
  intro j
  have h0:=abs_le.mp (hy (h.1.symm j))
  have h1:=abs_le.mp (hy i)
  unfold actualFirstAffineSignedStoredLift432 actualFirstAffineSignedLift432 actualFirstAffineSign432 firstLiftedAxis432
  rw [abs_le]
  cases h.2 i <;> cases h.2 (h.1.symm j) <;> by_cases hj:j=h.1 i <;>
    simp [hj,Pi.single_apply] <;> omega

theorem actualFirstAffineSignedTensorDiag432(h:ActualFirstSignedChannel432)(b:Fin 4→Fin 4→ℝ)(hdiag:∀i,b i i=0):
    ∀i,actualFirstAffineSignedTensor432 h b i i=0:=by
  intro i; simp [actualFirstAffineSignedTensor432,hdiag]

theorem actualFirstAffineSignedTensorSkew432(h:ActualFirstSignedChannel432)(b:Fin 4→Fin 4→ℝ)(hskew:∀i j,b i j= -b j i):
    ∀i j,actualFirstAffineSignedTensor432 h b i j= -actualFirstAffineSignedTensor432 h b j i:=by
  intro i j
  unfold actualFirstAffineSignedTensor432
  rw [hskew (h.1 i) (h.1 j)]
  ring

theorem actualFirstAffineSignedStoredValue432(h:ActualFirstSignedChannel432)(b:Fin 4→Fin 4→ℝ)
    (hdiag:∀i,b i i=0)(c:ℝ)(y:LiftVector)(i:Fin 4):
    (if h.2 i then firstLiftedAffine432 b c (actualFirstAffineSignedStoredLift432 h y i) (h.1 i)
     else -firstLiftedAffine432 b c (actualFirstAffineSignedStoredLift432 h y i) (h.1 i))=
      firstLiftedAffine432 (actualFirstAffineSignedTensor432 h b) c y i:=by
  have hAxis:(∑j:Fin 4,(firstLiftedAxis432 (h.1 i) j:ℝ)*b j (h.1 i))=0:=by
    rw [Finset.sum_eq_single (h.1 i)]
    · simp [firstLiftedAxis432,hdiag]
    · intro j _ hj;simp [firstLiftedAxis432,Pi.single_eq_of_ne hj]
    · simp
  have hShift:firstLiftedAffine432 b c (actualFirstAffineSignedStoredLift432 h y i) (h.1 i)=
      firstLiftedAffine432 b c (actualFirstAffineSignedLift432 h y) (h.1 i):=by
    unfold firstLiftedAffine432 actualFirstAffineSignedStoredLift432
    cases hs:h.2 i <;> simp [hs,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,hAxis]
  rw [hShift]
  have hSum:=Equiv.sum_comp h.1 (fun j:Fin 4=>(actualFirstAffineSignedLift432 h y j:ℝ)*b j (h.1 i))
  unfold firstLiftedAffine432
  rw [←hSum]
  simp only [actualFirstAffineSignedLift432,Equiv.symm_apply_apply,Int.cast_mul,actualFirstAffineSignedTensor432]
  cases hs:h.2 i <;> simp [actualFirstAffineSign432,hs]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstAffineSignedNativeStored432
#print axioms Step17Source.Occupied.Marked.actualFirstAffineSignedStoredValue432
