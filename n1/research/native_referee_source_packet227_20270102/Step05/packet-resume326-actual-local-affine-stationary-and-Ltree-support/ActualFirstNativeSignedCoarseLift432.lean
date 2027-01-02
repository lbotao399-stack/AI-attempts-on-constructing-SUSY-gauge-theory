import ActualFirstNativeCoarseRootLift432

/-! Exact original signed-site action and bounded integer coarse lift:
if the signed site has lift y then its original site has the inverse
signed lift with precisely the same coordinate absolute bounds. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFirstNativeSignedSiteInjective432(h:ActualFirstSignedChannel432):
    Function.Injective (actualOldNativeSignedPhysicalSite432 (n:=n) h):=by
  intro x y hxy
  apply siteCoordInjective
  intro i
  have he:=congrArg (fun q:Site n=>((coord q (h.1 i)).val:ZMod n)) hxy
  unfold actualOldNativeSignedPhysicalSite432 at he
  rw [fromNativeSiteCoord,fromNativeSiteCoord] at he
  have hs:(h.1.symm (h.1 i))=i:=h.1.symm_apply_apply i
  simp only [hs] at he
  change (if h.2 i then ((coord x i).val:ZMod n) else -((coord x i).val:ZMod n))=(if h.2 i then ((coord y i).val:ZMod n) else -((coord y i).val:ZMod n)) at he
  cases hg:h.2 i <;> simpa [hg] using he

def actualFirstNativeSignedInverseLift432(h:ActualFirstSignedChannel432)(y:LiftVector):LiftVector:=
    fun i=>actualFirstAffineSign432 h i*y (h.1 i)

theorem actualFirstNativeSignedInverseLiftRead432(h:ActualFirstSignedChannel432)(y:LiftVector):
    actualFirstAffineSignedLift432 h (actualFirstNativeSignedInverseLift432 h y)=y:=by
  funext j
  unfold actualFirstAffineSignedLift432 actualFirstNativeSignedInverseLift432 actualFirstAffineSign432
  rw [h.1.apply_symm_apply]
  cases hs:h.2 (h.1.symm j) <;> simp [hs]

theorem actualFirstNativeSignedCoarseLift432(h:ActualFirstSignedChannel432)(x:Site n)
    (y:LiftVector)(R:ℕ)(hy:∀j,|y j|≤(R:ℤ))
    (he:actualOldNativeSignedPhysicalSite432 h x=rawTopNativePeriodizeLiftSite432 (n:=n) y):
    ∃z:LiftVector,(∀j,|z j|≤(R:ℤ)) ∧ x=rawTopNativePeriodizeLiftSite432 (n:=n) z:=by
  let z:=actualFirstNativeSignedInverseLift432 h y
  refine ⟨z,?_,?_⟩
  · intro j
    unfold z actualFirstNativeSignedInverseLift432 actualFirstAffineSign432
    cases hg:h.2 j <;> simpa [hg] using hy (h.1 j)
  · apply actualFirstNativeSignedSiteInjective432 h
    rw [he,actualFirstAffineSignedNativeSite432]
    change _=rawTopNativePeriodizeLiftSite432 (actualFirstAffineSignedLift432 h (actualFirstNativeSignedInverseLift432 h y))
    rw [actualFirstNativeSignedInverseLiftRead432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSignedCoarseLift432
