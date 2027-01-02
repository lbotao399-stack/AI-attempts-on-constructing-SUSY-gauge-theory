import OriginalActualOutputBadMagnitudeCoverage851
import OriginalActualAllFlaggedOwnerCoverage851
import ActualOldFlaggedPacketUnion432
import Step05ActualFirstCompleteProjectedOccurrenceGraph432

/-! Physical same-face owner uniqueness plus true original overlap
graph attachment, for the first-three-grid actual complete support.
No numerical cancellation and no distinctness of operator slots. -/
namespace XuGap.ActualAllFlaggedOwnerCoverage851
open NativeSchwartz ActualSeedOwnerCardinality851
open scoped BigOperators
noncomputable section
variable {Y Seed:Type}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]
variable (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)

theorem originalActualNeighborSeedsSameOwner432
    (s t:Seed)(x y:Y)(hx:x∈sites s)(hy:y∈sites t)
    (hd:dist x y≤500*r):
    originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=by
  classical
  by_cases he:s=t
  · rw [he]
  have h1:x∈originalFullSeedHalo851 sites r s:=by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,by rw [dist_self]; positivity⟩
  have h2:x∈originalFullSeedHalo851 sites r t:=by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,hd⟩
  exact SimpleGraph.ConnectedComponent.eq.mpr
    (show (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Adj s t from
      ⟨he,fun hdis=>(Finset.disjoint_left.mp hdis) h1 h2⟩).reachable

variable {Key C:Type}[Fintype Key][DecidableEq Key]
variable (support:Key→Finset Y)
local notation "Graph"=>mixedPackingGraph944 support
local notation "Owner"=>originalFullSeedComponent851 sites r
variable (Bkey:Owner→Key)
variable (hB:∀s:Seed,originalFullSeedHalo851 sites r s⊆
  support (Bkey (originalFullSeedOwner851 sites r s)))

theorem originalActualFlagReadAttachesOwner432
    (s:Seed)(x:Y)(hx:x∈sites s)(i:Key)(hi:x∈support i):
    Graph.connectedComponentMk i=Graph.connectedComponentMk
      (Bkey (originalFullSeedOwner851 sites r s)):=by
  classical
  have hxH:x∈originalFullSeedHalo851 sites r s:=by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,by rw [dist_self]; positivity⟩
  let k:=Bkey (originalFullSeedOwner851 sites r s)
  by_cases he:i=k
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.eq.mpr
      (show Graph.Adj i k from ⟨he,
        fun hdis=>(Finset.disjoint_left.mp hdis) hi (hB s hxH)⟩).reachable

/-- A true flagged physical face read through ANY two incident vertices
belongs to the SAME physical mixed-packing component. The actual B
key is the one already required by the global seed-owner partition. -/
theorem originalActualFlagReadGammaUnique432
    (s t:Seed)(x y:Y)(hx:x∈sites s)(hy:y∈sites t)
    (hd:dist x y≤500*r)(i j:Key)(hi:x∈support i)(hj:y∈support j):
    Graph.connectedComponentMk i=Graph.connectedComponentMk j:=by
  have hs:=originalActualFlagReadAttachesOwner432 sites r hr support Bkey hB s x hx i hi
  have ht:=originalActualFlagReadAttachesOwner432 sites r hr support Bkey hB t y hy j hj
  rw [originalActualNeighborSeedsSameOwner432 sites r hr s t x y hx hy hd] at hs
  exact hs.trans ht.symm

end
end XuGap.ActualAllFlaggedOwnerCoverage851
