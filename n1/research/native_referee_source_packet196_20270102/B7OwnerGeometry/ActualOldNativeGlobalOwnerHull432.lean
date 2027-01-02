import ActualOldLocalSelectedOwnerUnion432
import OriginalActualGeneratedSeedGeometry851
namespace Step17Source.Occupied.Marked
open XuGap NativeSchwartz ActualGeneratedSeedGeometry851
noncomputable section
set_option maxHeartbeats 200000
variable {m:ℕ}[NeZero m]{Seed:Type}[Fintype Seed]
local instance b7HullMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (sites:Seed→Finset (NativeSite m))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance b7HullOwnerDecEq:DecidableEq Owner:=Classical.decEq _
def actualOldNativeGlobalFullOwnerRoster432:Finset Owner:=Finset.univ.image (originalFullSeedOwner851 sites r)
def actualOldNativeGlobalFullOwnerHull432(o:Owner):Finset (NativeSite m):=
  ((Finset.univ.filter fun s:Seed=>originalFullSeedOwner851 sites r s=o).biUnion
    (originalFullSeedHalo851 sites r))
theorem actualOldNativeGlobalFullOwnerRosterMem432(o:Owner):o∈actualOldNativeGlobalFullOwnerRoster432 sites r:=by
  classical
  refine SimpleGraph.ConnectedComponent.ind (fun s=>?_) o
  exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
theorem actualOldNativeGlobalOwnerHaloSubset432(s:Seed):
    originalFullSeedHalo851 sites r s⊆actualOldNativeGlobalFullOwnerHull432 sites r (originalFullSeedOwner851 sites r s):=by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hx⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGlobalFullOwnerRosterMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGlobalOwnerHaloSubset432
