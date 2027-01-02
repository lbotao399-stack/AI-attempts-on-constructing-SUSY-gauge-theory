import Step05ActualOriginalMIDDeclaredStencilOwner432
import Mathlib.Tactic

/-! Literal adjacency anchor set of the original changed-region graph.
A stored link's endpoints plus every actual plaquette base containing it.
The set is for owner connectivity only, not an extra numeric read or
enlarged changed-support stencil. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualMIDOwnerAdjacencySite432 (e:ActualMidStoredLink432 N):Finset (Paper.Lattice N):=by
  classical
  exact Finset.univ.filter fun x=>x∈actualMidLinkEndSites432 e ∨
    ∃ i j,e∈actualMidPlaquetteStoredLinks432 x i j

def actualMIDOwnerAdjacencyProjection432 (L:ℕ)(cutN:Paper.Lattice N)
    (e:ActualMidStoredLink432 N):Finset (NativeSite M.val):=by
  classical
  exact (actualMIDOwnerAdjacencySite432 e).image
    (fun x=>nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm x))

theorem actualMIDChangedAdjHasOwnerAnchor432 (L:ℕ)(cutN:Paper.Lattice N)
    (C:Finset (ActualMidStoredLink432 N))(e f:C)
    (h:(actualMidChangedRegionGraph432 C).Adj e f):
    ∃u:NativeSite M.val,u∈actualMIDOwnerAdjacencyProjection432 L cutN e.1 ∧
      u∈actualMIDOwnerAdjacencyProjection432 L cutN f.1:=by
  classical
  rcases h.2 with h|h
  · obtain ⟨x,he,hf⟩:=h
    refine ⟨nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm x),?_,?_⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl he⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hf⟩,rfl⟩
  · obtain ⟨x,i,j,he,hf⟩:=h
    refine ⟨nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm x),?_,?_⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨i,j,he⟩⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨i,j,hf⟩⟩,rfl⟩

theorem actualMIDChangedAdjSameOriginalOwner432 {Seed:Type*}[Fintype Seed]
    (L:ℕ)(cutN:Paper.Lattice N)(C:Finset (ActualMidStoredLink432 N))
    (sites:Seed→Finset (NativeSite M.val))(b:ℕ)
    (chosenSeed:C→Seed)
    (hCover:∀e:C,actualMIDOwnerAdjacencyProjection432 L cutN e.1⊆
      originalFullSeedHalo851 sites (b:ℝ) (chosenSeed e))
    (e f:C)(h:(actualMidChangedRegionGraph432 C).Adj e f):
    originalFullSeedOwner851 sites (b:ℝ) (chosenSeed e)=
      originalFullSeedOwner851 sites (b:ℝ) (chosenSeed f):=by
  obtain ⟨x,he,hf⟩:=actualMIDChangedAdjHasOwnerAnchor432 (M:=M) L cutN C e f h
  exact actualOriginalH500HaloSharedOwner432 sites b _ _ x (hCover e he) (hCover f hf)
/-- Any connected actual region has one original seed owner. Uses the
actual given region graph and chosen stencil witness, not numerical zero. -/
theorem actualMIDChangedRegionSameOriginalOwner432 {Seed:Type*}[Fintype Seed]
    (L:ℕ)(cutN:Paper.Lattice N)(C:Finset (ActualMidStoredLink432 N))
    (sites:Seed→Finset (NativeSite M.val))(b:ℕ)
    (chosenSeed:C→Seed)
    (hCover:∀e:C,actualMIDOwnerAdjacencyProjection432 L cutN e.1⊆
      originalFullSeedHalo851 sites (b:ℝ) (chosenSeed e))
    (e f:C)(h:(actualMidChangedRegionGraph432 C).Reachable e f):
    originalFullSeedOwner851 sites (b:ℝ) (chosenSeed e)=
      originalFullSeedOwner851 sites (b:ℝ) (chosenSeed f):=by
  obtain ⟨w⟩:=h
  induction w with
  | nil => rfl
  | @cons u v z huv p ih =>
      exact (actualMIDChangedAdjSameOriginalOwner432 L cutN C sites b chosenSeed hCover u v huv).trans ih

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualMIDChangedRegionSameOriginalOwner432
