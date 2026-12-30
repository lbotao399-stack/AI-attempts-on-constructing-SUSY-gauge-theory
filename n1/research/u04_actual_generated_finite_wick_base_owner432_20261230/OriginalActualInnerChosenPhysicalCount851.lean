import OriginalActualGeneratedNoiseOwner851
import OriginalActualLocalOwnerClosureRawSeed851
import Mathlib.Tactic

/-! Actual chosen component seed inventory and native raw threshold
superset. The count is of chosen physical labels (once), not every
large field compatible with an optional profile decision. -/
namespace XuGap.ActualInnerChosenPhysicalCount851
open ActualGeneratedSeedGeometry851 ActualGeneratedOwnerClosure851 ActualGeneratedOwnerNeighbor851
 ActualInnerOwnerRefinement851 ActualChosenSeedSector851 ActualLocalOwnerRawSeed851
 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def componentPhysicalSeeds (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r):Finset (F⊕(B⊕Flag)):=
  (actualInnerSeeds (generatedSeedSites X L flag Sf Sn Bad) r A).map ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] in
theorem actualComponentPhysicalCard (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r):
    (componentPhysicalSeeds X L flag Sf Sn Bad r A).card=
      (actualInnerSeeds (generatedSeedSites X L flag Sf Sn Bad) r A).card:=Finset.card_map _

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] in
theorem actualComponentPhysicalSubset (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r):
    componentPhysicalSeeds X L flag Sf Sn Bad r A⊆actualChosenSeeds Sf Sn Bad:=by
  intro l hl
  obtain ⟨s,hs,rfl⟩:=Finset.mem_map.mp hl
  exact s.property

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] in
theorem actualComponentFineAssigned (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(hr:0≤r)(A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r):
    (componentPhysicalSeeds X L flag Sf Sn Bad r A).toLeft⊆generatedFineOwner X L flag Sf Sn Bad r A:=by
  classical
  intro p hp
  have hh:Sum.inl p∈componentPhysicalSeeds X L flag Sf Sn Bad r A:=by simpa using hp
  obtain ⟨s,hs,he⟩:=Finset.mem_map.mp hh
  change s.val=Sum.inl p at he
  have hA:actualInnerOwner (generatedSeedSites X L flag Sf Sn Bad) r s=A:=(Finset.mem_filter.mp hs).2
  have hanchor:generatedSeedAnchor X L flag Sf Sn Bad s=nativeCenteredParent (m:=m) L (X.fx p):=by
    unfold generatedSeedAnchor
    rw [he]
    rfl
  have hh:=actualGeneratedSeedInnerMask X L flag Sf Sn Bad r hr s
  rw [hA,hanchor] at hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩

omit [Fintype F] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] in
theorem actualComponentNoiseAssigned (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(hr:0≤r)(A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r):
    (componentPhysicalSeeds X L flag Sf Sn Bad r A).toRight.toLeft⊆generatedNoiseOwner X L flag Sf Sn Bad r A:=by
  classical
  intro b hb
  have hh:Sum.inr (Sum.inl b)∈componentPhysicalSeeds X L flag Sf Sn Bad r A:=by simpa using hb
  obtain ⟨s,hs,he⟩:=Finset.mem_map.mp hh
  change s.val=Sum.inr (Sum.inl b) at he
  have hA:actualInnerOwner (generatedSeedSites X L flag Sf Sn Bad) r s=A:=(Finset.mem_filter.mp hs).2
  have hanchor:generatedSeedAnchor X L flag Sf Sn Bad s=toNativeSite (X.bond b).1:=by
    unfold generatedSeedAnchor
    rw [he]
    rfl
  have hh:=actualGeneratedSeedInnerMask X L flag Sf Sn Bad r hr s
  rw [hA,hanchor] at hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩

omit [Fintype C] [Fintype K] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] in
theorem actualComponentChosenCountNativeSuperset (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(hr:0≤r)(A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r)
    (δ W:ℝ)
    (hf:∀ p∈Sf,δ*X.t≤chord (X.fineGroup p))
    (hn:∀ b∈Sn,W*X.t≤chord (X.noiseGroup b)):
    let Q:=componentPhysicalSeeds X L flag Sf Sn Bad r A
    (actualInnerSeeds (generatedSeedSites X L flag Sf Sn Bad) r A).card≤
      actualN X (generatedFineOwner X L flag Sf Sn Bad r A) (generatedNoiseOwner X L flag Sf Sn Bad r A) Q.toRight.toRight δ W:=by
  classical
  let Q:=componentPhysicalSeeds X L flag Sf Sn Bad r A
  have hsub:=actualComponentPhysicalSubset X L flag Sf Sn Bad r A
  have hSf:Q.toLeft⊆Sf:=by
    intro p hp
    have hh:Sum.inl p∈Q:=by simpa using hp
    simpa [actualChosenSeeds] using hsub hh
  have hSn:Q.toRight.toLeft⊆Sn:=by
    intro b hb
    have hh:Sum.inr (Sum.inl b)∈Q:=by simpa using hb
    simpa [actualChosenSeeds] using hsub hh
  have hQ:actualChosenSeeds Q.toLeft Q.toRight.toLeft Q.toRight.toRight=Q:=by
    unfold actualChosenSeeds
    rw [Finset.toLeft_disjSum_toRight,Finset.toLeft_disjSum_toRight]
  have hh:=actualListedCountNativeSuperset X Q.toLeft (generatedFineOwner X L flag Sf Sn Bad r A)
    Q.toRight.toLeft (generatedNoiseOwner X L flag Sf Sn Bad r A) Q.toRight.toRight δ W
    (actualComponentFineAssigned X L flag Sf Sn Bad r hr A)
    (actualComponentNoiseAssigned X L flag Sf Sn Bad r hr A)
    (fun p hp=>hf p (hSf hp)) (fun b hb=>hn b (hSn hb))
  rw [hQ,actualComponentPhysicalCard X L flag Sf Sn Bad r A] at hh
  exact hh

end
end XuGap.ActualInnerChosenPhysicalCount851
#print axioms XuGap.ActualInnerChosenPhysicalCount851.actualComponentPhysicalCard
#print axioms XuGap.ActualInnerChosenPhysicalCount851.actualComponentPhysicalSubset
#print axioms XuGap.ActualInnerChosenPhysicalCount851.actualComponentFineAssigned
#print axioms XuGap.ActualInnerChosenPhysicalCount851.actualComponentNoiseAssigned
#print axioms XuGap.ActualInnerChosenPhysicalCount851.actualComponentChosenCountNativeSuperset
