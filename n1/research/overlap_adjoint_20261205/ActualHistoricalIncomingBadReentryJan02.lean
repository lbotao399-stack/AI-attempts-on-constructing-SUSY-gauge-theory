import ActualOldOccupiedInheritedGuardedPrior432
import OriginalActualOutputBadMagnitudeCoverage851
import ActualPhysicalRowMatrixRegistration432
import ActualOldOrdinaryOriginalTuplePath432

/-! Same historical output/current input flag predicate. The
previous output uses the literal registered positive plaquette
type, not an arbitrary surjective face callback. The actual
chronological field/threshold equality remains explicit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualOwnerAllFlaggedMagnitude851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B K:Type}[Fintype F][Fintype B][Fintype K][DecidableEq F][DecidableEq B]
variable (R:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=RegisteredFace m)(K:=K))
variable (U:Config m)(t:ℝ)
variable (hV:R.V=U)(ht:R.tc=t)
variable (hcx:∀q:RegisteredFace m,R.cx q=q.1)
variable (hμ:∀q:RegisteredFace m,R.cμ q=orderedFaceAxis q.2 0)
variable (hν:∀q:RegisteredFace m,R.cν q=orderedFaceAxis q.2 1)
theorem actualHistoricalNativeSiteInjectiveJan02:
    Function.Injective (toNativeSite : Site m→NativeSite m):=by
  intro x y h
  have he:=congrArg (fromNativeSite : NativeSite m→Site m) h
  simpa only [actualOldOrdinaryOriginalTupleFromTo432] using he

/-- Every one of the four true actual incident vertices agrees.
The native/site conversion is the actual coordinate equivalence,
not a parent/centered-copy change at the historical boundary. -/
theorem actualHistoricalRegisteredFaceIncidentJan02(q:RegisteredFace m)(x:Site m):
    toNativeSite x∈outputFaceIncident R q↔x∈actualOldIncomingFaceVertices432 q:=by
  classical
  simp [outputFaceIncident,actualOldIncomingFaceVertices432,hcx q,hμ q,hν q,(actualHistoricalNativeSiteInjectiveJan02 (m:=m)).eq_iff]

/-- Both exact historical threshold and the complete registered
positive plaquette are retained. Strict inequality is the same
one, including threshold equality on both sides. -/
theorem actualHistoricalRegisteredFaceFlagJan02(q:RegisteredFace m):
    q∈flaggedOutputSet R Finset.univ↔
      t<chord (plaquetteGroup U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)):=by
  classical
  simp [flaggedOutputSet,Input.coarseGroup,hV,ht,hcx q,hμ q,hν q]

theorem actualHistoricalRegisteredBadReentryJan02(x:Site m):
    actualOldIncomingFlagBad432 U t x=true↔toNativeSite x∈actualOutputBadSites R:=by
  classical
  simp only [actualOldIncomingFlagBad432,decide_eq_true_eq]
  constructor
  · rintro ⟨q,hx,hq⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨q,(actualHistoricalRegisteredFaceFlagJan02 R U t hV ht hcx hμ hν q).2 hq,
      (actualHistoricalRegisteredFaceIncidentJan02 R hcx hμ hν q x).2 hx⟩
  · intro hx
    obtain ⟨q,hq,hi⟩:=Finset.mem_biUnion.mp hx
    exact ⟨q,(actualHistoricalRegisteredFaceIncidentJan02 R hcx hμ hν q x).1 hi,
      (actualHistoricalRegisteredFaceFlagJan02 R U t hV ht hcx hμ hν q).1 hq⟩

/-- Current outside-good genuinely excludes bad sites of the
same preceding actual output on that precise historical support.
This is the condition consumed by the minimal grouped K cap,
not an implication that assigned flags must themselves be live. -/
theorem actualHistoricalOutsideGoodReentryJan02(X D:Finset (Site m))
    (hgood:actualOldOccupiedIncomingGood432 U t (X\D)=true):
    ∀x∈(X.image toNativeSite)\(D.image toNativeSite),x∉actualOutputBadSites R:=by
  classical
  have hg:∀u∈X\D,actualOldIncomingFlagBad432 U t u=false:=by
    simpa [actualOldOccupiedIncomingGood432] using hgood
  intro x hx hbad
  obtain ⟨hxX,hxD⟩:=Finset.mem_sdiff.mp hx
  obtain ⟨u,hu,he⟩:=Finset.mem_image.mp hxX
  have hnot:u∉D:=by
    intro hd
    exact hxD (Finset.mem_image.mpr ⟨u,hd,he⟩)
  have hfalse:=hg u (Finset.mem_sdiff.mpr ⟨hu,hnot⟩)
  have ht':actualOldIncomingFlagBad432 U t u=true:=
    (actualHistoricalRegisteredBadReentryJan02 R U t hV ht hcx hμ hν u).2 (by simpa [he] using hbad)
  simp_all

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalRegisteredBadReentryJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalOutsideGoodReentryJan02
