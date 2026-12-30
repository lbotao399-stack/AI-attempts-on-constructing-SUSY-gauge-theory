import OriginalActualTypedSeedHitCount851
import OriginalActualSeedOwnerCardinality851
import OriginalActualChosenSeedSector851
import Mathlib.Tactic

/-! Bind the maximal native typed halo-hit count to literal actual
chosen profile components, via the original full-incident halo owner.
Each original selected owner contributes exactly its actual stored
fine-face, noise-bond and flag identities; extra exterior decorations
are not part of this seed geometry count. -/
namespace XuGap.ActualTypedSeedBall851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
 ActualChosenSeedSector851 NativeSchwartz ActualNativeOwnerFineCount851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance :PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

abbrev Chosen (Sf:Finset (StoredFace (n:=n)))(Sn:Finset (ActualFiniteSU2OverlapU01.Link m))
    (Bad:Finset (ActualFiniteSU2OverlapU01.Site m)):Type:=
  actualChosenSeeds Sf Sn Bad

def chosenIncidence (L:ℕ)(Sf:Finset (StoredFace (n:=n)))(Sn:Finset (ActualFiniteSU2OverlapU01.Link m))
    (Bad:Finset (ActualFiniteSU2OverlapU01.Site m))(s:Chosen Sf Sn Bad):Finset (NativeSite m):=
  possibleIncident L s.val

abbrev ChosenOwner (L:ℕ)(Sf:Finset (StoredFace (n:=n)))(Sn:Finset (ActualFiniteSU2OverlapU01.Link m))
    (Bad:Finset (ActualFiniteSU2OverlapU01.Site m))(r:ℝ):Type:=
  originalFullSeedComponent851 (chosenIncidence L Sf Sn Bad) r

theorem actualChosenHalo (L:ℕ)(Sf:Finset (StoredFace (n:=n)))(Sn:Finset (ActualFiniteSU2OverlapU01.Link m))
    (Bad:Finset (ActualFiniteSU2OverlapU01.Site m))(r:ℝ)(s:Chosen Sf Sn Bad):
    originalFullSeedHalo851 (chosenIncidence L Sf Sn Bad) r s=possibleSeedHalo L r s.val:=by
  classical
  ext x
  simp only [originalFullSeedHalo851,possibleSeedHalo,Finset.mem_filter,Finset.mem_univ,true_and]
  apply exists_congr
  intro y
  change (y∈possibleIncident L s.val∧(nativeSupDist x y:ℝ)≤500*r)↔
    (y∈possibleIncident L s.val∧(nativeSupDist y x:ℝ)≤500*r)
  rw [nativeSupSymm x y]

def chosenOwnerSeedImage {L:ℕ}{Sf:Finset (StoredFace (n:=n))}{Sn:Finset (ActualFiniteSU2OverlapU01.Link m)}
    {Bad:Finset (ActualFiniteSU2OverlapU01.Site m)}{r:ℝ}(A:ChosenOwner L Sf Sn Bad r):Finset (AllSeed n m):=by
  classical
  letI:Fintype A:=Fintype.ofFinite A
  exact Finset.univ.image (fun a:A=>a.val.val)

theorem actualChosenOwnerImageCard {L:ℕ}{Sf:Finset (StoredFace (n:=n))}{Sn:Finset (ActualFiniteSU2OverlapU01.Link m)}
    {Bad:Finset (ActualFiniteSU2OverlapU01.Site m)}{r:ℝ}(A:ChosenOwner L Sf Sn Bad r):
    letI:Fintype A:=Fintype.ofFinite A
    (chosenOwnerSeedImage A).card=Fintype.card A:=by
  classical
  letI:Fintype A:=Fintype.ofFinite A
  unfold chosenOwnerSeedImage
  have hinj:Function.Injective (fun a:A=>a.val.val):=fun a b h=>Subtype.val_injective (Subtype.val_injective h)
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ]

theorem actualChosenOwnerImageConnected {L:ℕ}{Sf:Finset (StoredFace (n:=n))}{Sn:Finset (ActualFiniteSU2OverlapU01.Link m)}
    {Bad:Finset (ActualFiniteSU2OverlapU01.Site m)}{r:ℝ}(A:ChosenOwner L Sf Sn Bad r):
    ((seedOverlapGraph L r).induce (↑(chosenOwnerSeedImage A):Set (AllSeed n m))).Connected:=by
  classical
  letI:Fintype A:=Fintype.ofFinite A
  let I:=chosenOwnerSeedImage A
  let f:A.toSimpleGraph →g ((seedOverlapGraph L r).induce (↑I:Set (AllSeed n m))):={
    toFun:=fun a=>⟨a.val.val,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
    map_rel':=by
      intro a b hab
      change (a.val≠b.val)∧
        ¬Disjoint (originalFullSeedHalo851 (chosenIncidence L Sf Sn Bad) r a.val)
          (originalFullSeedHalo851 (chosenIncidence L Sf Sn Bad) r b.val) at hab
      change a.val.val≠b.val.val∧¬Disjoint (possibleSeedHalo L r a.val.val) (possibleSeedHalo L r b.val.val)
      exact ⟨fun h=>hab.1 (Subtype.val_injective h),by
        simpa only [actualChosenHalo] using hab.2⟩
  }
  have hsurj:Function.Surjective f:=by
    intro s
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp s.property
    exact ⟨a,Subtype.ext ha⟩
  exact A.connected_toSimpleGraph.map f hsurj

theorem actualChosenOwnerHit {L:ℕ}{Sf:Finset (StoredFace (n:=n))}{Sn:Finset (ActualFiniteSU2OverlapU01.Link m)}
    {Bad:Finset (ActualFiniteSU2OverlapU01.Site m)}{r:ℝ}(A:ChosenOwner L Sf Sn Bad r)
    (x:NativeSite m)(hx:∃ a:A,x∈originalFullSeedHalo851 (chosenIncidence L Sf Sn Bad) r a.val):
    (chosenOwnerSeedImage A)∈actualHitSeedSets (n:=n) L r x (chosenOwnerSeedImage A).card:=by
  classical
  letI:Fintype A:=Fintype.ofFinite A
  obtain ⟨a,ha⟩:=hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),rfl,
    actualChosenOwnerImageConnected A,?_⟩
  exact ⟨a.val.val,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,by
    simpa only [actualChosenHalo] using ha⟩

end
end XuGap.ActualTypedSeedBall851
#print axioms XuGap.ActualTypedSeedBall851.actualChosenHalo
#print axioms XuGap.ActualTypedSeedBall851.actualChosenOwnerImageCard
#print axioms XuGap.ActualTypedSeedBall851.actualChosenOwnerImageConnected
#print axioms XuGap.ActualTypedSeedBall851.actualChosenOwnerHit
