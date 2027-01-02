import ActualGeneratedPhysicalLocalPacketOwned432
import XuGap.OriginalMixedPackingComponents944
namespace XuGap.ActualOutputBadMagnitudeCoverage851
open XuGap NativeSchwartz ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualChosenSeedSector851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualOwnerAllFlaggedMagnitude851 ActualAllFlaggedOwnerCoverage851
 ActualInnerUnionMagnitude851 ActualInnerUnionReserve851 ActualSeedOwnerCardinality851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
local instance b7LocalPhysicalMarkedComponentMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (L:ℕ)(Sf:Finset F)(Sn:Finset B)(r:ℝ)
local notation "Bad" => actualOutputBadSites X
local notation "sites" => generatedSeedSites X L (fun x : NativeSite m=>x) Sf Sn Bad
variable {Key:Type}
def actualGeneratedPhysicalOwnersInComponent432 (support:Key→Finset (NativeSite m))
    (ownerKey:originalFullSeedComponent851 sites r→Key)(comp:(mixedPackingGraph944 support).ConnectedComponent):Finset (originalFullSeedComponent851 sites r):=by
  classical
  exact Finset.univ.filter (fun o=>(mixedPackingGraph944 support).connectedComponentMk (ownerKey o)=comp)

theorem actualGeneratedPhysicalMarkedOwnersInComponent432 (hr:0≤r)(P:Finset C)
    (support:Key→Finset (NativeSite m))(ownerKey:originalFullSeedComponent851 sites r→Key)
    (markKey:↥(flaggedOutputSet X P)→Key)(comp:(mixedPackingGraph944 support).ConnectedComponent)
    (hOwnerHalo:∀s:actualChosenSeeds Sf Sn Bad,originalFullSeedHalo851 sites r s⊆support (ownerKey (originalFullSeedOwner851 sites r s)))
    (hMarkBase:∀q:↥(flaggedOutputSet X P),toNativeSite (X.cx q.val)∈support (markKey q))
    (hMarkComp:∀q,(mixedPackingGraph944 support).connectedComponentMk (markKey q)=comp):
    actualGeneratedPhysicalMarkedOwners432 X L Sf Sn r P⊆actualGeneratedPhysicalOwnersInComponent432 X L Sf Sn r support ownerKey comp:=by
  classical
  intro own hown
  unfold actualGeneratedPhysicalMarkedOwners432 at hown
  obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hown
  let s:=actualGeneratedPhysicalMarkedFaceSeed432 X Sf Sn P q
  let x:=toNativeSite (X.cx q.val)
  have hs:x∈sites s:=by simp [x,generatedSeedSites,s,actualGeneratedPhysicalMarkedFaceSeed432]
  have hh:x∈originalFullSeedHalo851 sites r s:=by
    unfold originalFullSeedHalo851
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hs,by rw [dist_self]; positivity⟩
  let a:=ownerKey (originalFullSeedOwner851 sites r s)
  let b:=markKey q
  have ha:x∈support a:=hOwnerHalo s hh
  have hb:x∈support b:=hMarkBase q
  have hc:(mixedPackingGraph944 support).connectedComponentMk a=(mixedPackingGraph944 support).connectedComponentMk b:=by
    by_cases h:a=b
    · rw [h]
    · exact SimpleGraph.ConnectedComponent.eq.mpr (show (mixedPackingGraph944 support).Adj a b from ⟨h,fun hd=>(Finset.disjoint_left.mp hd) ha hb⟩).reachable
  unfold actualGeneratedPhysicalOwnersInComponent432
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.trans (hMarkComp q)⟩
end
end XuGap.ActualOutputBadMagnitudeCoverage851
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualGeneratedPhysicalMarkedOwnersInComponent432
