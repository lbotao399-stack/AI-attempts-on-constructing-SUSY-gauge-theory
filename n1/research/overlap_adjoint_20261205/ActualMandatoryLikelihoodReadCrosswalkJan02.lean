import ActualOldReverseRawPredictorCompleteRead432
import ActualOldNativeRawFullBondLikelihoodReadLocal432

/-! Original old complete read roster used by direct master is exactly
the strict actual native full all-branch roster. Distinct nested unions
are finite set reindex only. No rewrite of actual ordered paths or raw
branch weight. Source candidate, pending original common-core coimport. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851 ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

theorem actualMandatoryRawSiteReadCrosswalkJan02(y:Site m):
    rawFrameCompleteReads432 G y=actualOldNativeRawFullSiteReads432 G y:=by
  classical
  ext e
  simp only [rawFrameCompleteReads432,rawFrameTestReads432,rawFrameAxialReads432,
    rawFrameEligibilityReads432,actualOldNativeRawFullSiteReads432,
    actualOldNativeRawFullPairReads432,actualOldNativeRawFullRootReads432,
    actualOldNativeRawFullAxialReads432,actualOldNativeRawFullEdgeReads432,
    actualOldNativeRawFullFaceReads432,rawFacePhysicalReads432,
    actualOldNativeRawFaceStoredReads432,Finset.mem_union,Finset.mem_biUnion,
    Finset.mem_univ,true_and,Prod.exists] <;> tauto

theorem actualMandatoryRawBondReadCrosswalkJan02(e:Link m):
    rawBondCompleteReads432 G e=actualOldNativeRawFullBondReads432 G e:=by
  unfold rawBondCompleteReads432 actualOldNativeRawFullBondReads432
    actualOldNativeRawFullStraightReads432
  rw [actualMandatoryRawSiteReadCrosswalkJan02 G e.1,
    actualMandatoryRawSiteReadCrosswalkJan02 G (advance e.1 e.2)]
  rfl

theorem actualMandatoryStoredSiteCrosswalkJan02(y:NativeSite m):
    actualOldLikelihoodStoredSite432 y=fromNativeSite y:=by
  rw [←actualOldNativeLikelihoodPhysicalSiteFromNative432
    (actualOldLikelihoodStoredSite432 y),actualOldLikelihoodStoredSite_toNative432]
  rfl

theorem actualMandatoryLikelihoodReadCrosswalkJan02(k:ActualOldReverseLikelihoodKey432 m):
    rawLikelihoodCompleteReads432 G k=actualOldNativeRawFullLikelihoodKeyReads432 G k:=by
  rcases k with ⟨y,o⟩
  cases o with
  | none =>
    unfold rawLikelihoodCompleteReads432 actualOldNativeRawFullLikelihoodKeyReads432
      actualOldNativeRawFullLikelihoodReads432
    rw [actualMandatoryStoredSiteCrosswalkJan02]
    exact actualMandatoryRawSiteReadCrosswalkJan02 G _
  | some a =>
    unfold rawLikelihoodCompleteReads432 actualOldNativeRawFullLikelihoodKeyReads432
      actualOldNativeRawFullLikelihoodReads432
    rw [actualMandatoryStoredSiteCrosswalkJan02]
    exact actualMandatoryRawBondReadCrosswalkJan02 G _

theorem actualMandatoryLikelihoodRawReplayJan02(U V:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (k:ActualOldReverseLikelihoodKey432 m)
    (h:∀e∈rawLikelihoodCompleteReads432 G k,U e=V e):
    actualOldNativeRawReverseLikelihoodKey432 G U a b k=
      actualOldNativeRawReverseLikelihoodKey432 G V a b k:=by
  apply actualOldNativeRawFullLikelihoodKeyLocal432 G U V a b k
  simpa only [actualMandatoryLikelihoodReadCrosswalkJan02 G k] using h
end
end XuGap.ActualOldReverseRawTaggedPredictor432
