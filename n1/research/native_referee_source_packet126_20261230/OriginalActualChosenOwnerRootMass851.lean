import OriginalActualTypedChosenOwnerCount851
import OriginalActualTypedSeedHitMass851
import Mathlib.Tactic

/-! Actual selected full-incident original owner count binds to the
same native seed-only rooted mass. No duplicate owner geometry is
charged within one true selected profile set. -/
namespace XuGap.ActualTypedSeedBall851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
 ActualSeedOwnerCardinality851 NativeSchwartz
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance :PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {L:ℕ}{Sf:Finset (StoredFace (n:=n))}{Sn:Finset (ActualFiniteSU2OverlapU01.Link m)}
    {Bad:Finset (ActualFiniteSU2OverlapU01.Site m)}{r:ℝ}

theorem actualChosenOwnerNativeCount (A:ChosenOwner L Sf Sn Bad r):
    nativeOwnerCount (chosenIncidence L Sf Sn Bad) r A=(chosenOwnerSeedImage A).card:=by
  classical
  letI:Fintype A:=Fintype.ofFinite A
  let e:A≃↥(nativeOwnerSeeds (chosenIncidence L Sf Sn Bad) r A):={
    toFun:=fun a=>⟨a.val,(nativeOwnerMembership _ _ _ _).mpr ((A.mem_supp_iff _).mp a.property)⟩
    invFun:=fun a=>⟨a.val,(A.mem_supp_iff _).mpr ((nativeOwnerMembership _ _ _ _).mp a.property)⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
  }
  rw [actualChosenOwnerImageCard A]
  have h:=Fintype.card_congr e
  simpa [nativeOwnerCount] using h.symm

theorem actualChosenOwnerImagesInjective :
    Function.Injective (chosenOwnerSeedImage (L:=L) (Sf:=Sf) (Sn:=Sn) (Bad:=Bad) (r:=r)):=by
  classical
  intro A A' h
  letI:Fintype A:=Fintype.ofFinite A
  letI:Fintype A':=Fintype.ofFinite A'
  obtain ⟨a⟩:=A.connected_toSimpleGraph.nonempty
  have hma:a.val.val∈chosenOwnerSeedImage A:=Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  rw [h] at hma
  obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hma
  have hab:a.val=b.val:=Subtype.val_injective hb.symm
  have ha:(mixedPackingGraph944 (originalFullSeedHalo851 (chosenIncidence L Sf Sn Bad) r)).connectedComponentMk a.val=A:=
    (A.mem_supp_iff _).mp a.property
  have hb':(mixedPackingGraph944 (originalFullSeedHalo851 (chosenIncidence L Sf Sn Bad) r)).connectedComponentMk b.val=A':=
    (A'.mem_supp_iff _).mp b.property
  rw [hab] at ha
  exact ha.symm.trans hb'

theorem actualChosenOwnerRootMass (hL:0<L)(hn:n=L*m)(hr:0≤r)
    (O:Finset (ChosenOwner L Sf Sn Bad r))(x:NativeSite m)
    (hx:∀A∈O,∃a:A,x∈originalFullSeedHalo851 (chosenIncidence L Sf Sn Bad) r a.val)
    (q:ℝ)(hq:0≤q)(hsmall:(seedBoundNat L (1000*r+4):ℝ)^2*q<1):
    (∑A∈O,q^(nativeOwnerCount (chosenIncidence L Sf Sn Bad) r A))≤
      (seedBoundNat L (500*r+2):ℝ)*q/(1-(seedBoundNat L (1000*r+4):ℝ)^2*q):=by
  classical
  let S:=O.image (chosenOwnerSeedImage (L:=L) (Sf:=Sf) (Sn:=Sn) (Bad:=Bad) (r:=r))
  have hsub:S⊆allPhysicalHitSeedSets (n:=n) L r x:=by
    intro X hX
    obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hX
    have hh:=actualChosenOwnerHit A x (hx A hA)
    obtain ⟨hu,_,hc,hw⟩:=Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨hu,hc,hw⟩
  calc
    _=∑A∈O,q^(chosenOwnerSeedImage A).card:=by
      apply Finset.sum_congr rfl
      intro A _
      rw [actualChosenOwnerNativeCount A]
    _=∑X∈S,q^X.card:=by
      symm
      apply Finset.sum_image
      intro a _ b _ h
      exact actualChosenOwnerImagesInjective h
    _≤∑X∈allPhysicalHitSeedSets (n:=n) L r x,q^X.card:=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun X _ _=>pow_nonneg hq _)
    _≤_:=actualRootedSeedMass L hL hn r hr x q hq hsmall

end
end XuGap.ActualTypedSeedBall851
#print axioms XuGap.ActualTypedSeedBall851.actualChosenOwnerNativeCount
#print axioms XuGap.ActualTypedSeedBall851.actualChosenOwnerImagesInjective
#print axioms XuGap.ActualTypedSeedBall851.actualChosenOwnerRootMass
