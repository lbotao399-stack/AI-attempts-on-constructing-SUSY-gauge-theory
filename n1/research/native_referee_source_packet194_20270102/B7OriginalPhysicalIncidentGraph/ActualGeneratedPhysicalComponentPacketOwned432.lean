import ActualGeneratedPhysicalLocalPacketOwned432
import OriginalActualTypedSeedGeometry851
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
local instance b7LocalPhysicalIncidentComponentMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (L:ℕ)(Sf:Finset F)(Sn:Finset B)(r:ℝ)
local notation "Bad" => actualOutputBadSites X
local notation "sites" => generatedSeedSites X L (fun x : NativeSite m=>x) Sf Sn Bad
theorem actualGeneratedPhysicalFaceIncidentDist432 (q:C)(x:NativeSite m)(hx:x∈outputFaceIncident X q):
    dist x (toNativeSite (X.cx q))≤2:=by
  classical
  have he (u:Site m):ActualStoredFaceSelectorPrice851.anchor u=toNativeSite u:=by
    funext j; fin_cases j <;> rfl
  have hd(u:Site m)(j:Fin 4):dist (toNativeSite u) (toNativeSite (advance u j))≤1:=by
    change (ActualNativeFaceSelectorBall851.nativeSupDist _ _:ℝ)≤1
    rw [←he u,←he (advance u j)]
    exact_mod_cast ActualTypedSeedBall851.coarseAdvanceNear u j
  simp only [outputFaceIncident,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h|h|h
  · subst x; rw [dist_self]; norm_num
  · subst x; rw [dist_comm]; exact (hd _ _).trans (by norm_num)
  · subst x; rw [dist_comm]; exact (hd _ _).trans (by norm_num)
  · subst x; rw [dist_comm]; linarith [dist_triangle (toNativeSite (X.cx q)) (toNativeSite (advance (X.cx q) (X.cμ q))) (toNativeSite (advance (advance (X.cx q) (X.cμ q)) (X.cν q))),hd (X.cx q) (X.cμ q),hd (advance (X.cx q) (X.cμ q)) (X.cν q)]
variable {Key:Type}
def actualGeneratedPhysicalIncidentOwnersInComponent432 (support:Key→Finset (NativeSite m))
    (ownerKey:originalFullSeedComponent851 sites r→Key)(comp:(mixedPackingGraph944 support).ConnectedComponent):Finset (originalFullSeedComponent851 sites r):=by
  classical
  exact Finset.univ.filter (fun o=>(mixedPackingGraph944 support).connectedComponentMk (ownerKey o)=comp)
theorem actualGeneratedPhysicalMarkedIncidentOwnersInComponent432 (hr:1≤r)(P:Finset C)
    (support:Key→Finset (NativeSite m))(ownerKey:originalFullSeedComponent851 sites r→Key)
    (markKey:↥(flaggedOutputSet X P)→Key)(comp:(mixedPackingGraph944 support).ConnectedComponent)
    (hOwnerHalo:∀s:actualChosenSeeds Sf Sn Bad,originalFullSeedHalo851 sites r s⊆support (ownerKey (originalFullSeedOwner851 sites r s)))
    (hMarkIncident:∀q:↥(flaggedOutputSet X P),∃x∈outputFaceIncident X q.val,x∈support (markKey q))
    (hMarkComp:∀q,(mixedPackingGraph944 support).connectedComponentMk (markKey q)=comp):
    actualGeneratedPhysicalMarkedOwners432 X L Sf Sn r P⊆actualGeneratedPhysicalIncidentOwnersInComponent432 X L Sf Sn r support ownerKey comp:=by
  classical
  intro own hown
  unfold actualGeneratedPhysicalMarkedOwners432 at hown
  obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hown
  let s:=actualGeneratedPhysicalMarkedFaceSeed432 X Sf Sn P q
  let y:=toNativeSite (X.cx q.val)
  have hs:y∈sites s:=by simp [y,generatedSeedSites,s,actualGeneratedPhysicalMarkedFaceSeed432]
  obtain ⟨x,hx,hb⟩:=hMarkIncident q
  have hh:x∈originalFullSeedHalo851 sites r s:=by
    unfold originalFullSeedHalo851
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hs,by
      have hd:=actualGeneratedPhysicalFaceIncidentDist432 X q.val x hx
      change dist x y≤2 at hd
      linarith⟩
  let a:=ownerKey (originalFullSeedOwner851 sites r s)
  let b:=markKey q
  have ha:x∈support a:=hOwnerHalo s hh
  have hc:(mixedPackingGraph944 support).connectedComponentMk a=(mixedPackingGraph944 support).connectedComponentMk b:=by
    by_cases h:a=b
    · rw [h]
    · exact SimpleGraph.ConnectedComponent.eq.mpr (show (mixedPackingGraph944 support).Adj a b from ⟨h,fun hd=>(Finset.disjoint_left.mp hd) ha hb⟩).reachable
  unfold actualGeneratedPhysicalIncidentOwnersInComponent432
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.trans (hMarkComp q)⟩
def actualGeneratedPhysicalComponentPacket432 (P:Finset C)(support:Key→Finset (NativeSite m))
    (comp:(mixedPackingGraph944 support).ConnectedComponent):Finset C:=by
  classical
  exact P.filter fun q=>∃i:Key,(mixedPackingGraph944 support).connectedComponentMk i=comp ∧
    ∃x∈outputFaceIncident X q,x∈support i
theorem actualGeneratedPhysicalComponentPacketOwned432 (hr:1≤r)(P:Finset C)
    (support:Key→Finset (NativeSite m))(ownerKey:originalFullSeedComponent851 sites r→Key)
    (comp:(mixedPackingGraph944 support).ConnectedComponent)
    (hOwnerHalo:∀s:actualChosenSeeds Sf Sn Bad,originalFullSeedHalo851 sites r s⊆support (ownerKey (originalFullSeedOwner851 sites r s))):
    flaggedMagnitude X (actualGeneratedPhysicalComponentPacket432 X P support comp)≤
      ∑owner∈actualGeneratedPhysicalIncidentOwnersInComponent432 X L Sf Sn r support ownerKey comp,
        ownedFlaggedMagnitude X (actualInnerUnionMask sites r owner) (fun f=>toNativeSite (X.cx f)):=by
  classical
  let P0:=actualGeneratedPhysicalComponentPacket432 X P support comp
  have hex(q:↥(flaggedOutputSet X P0)):∃i:Key,(mixedPackingGraph944 support).connectedComponentMk i=comp ∧
      ∃x∈outputFaceIncident X q.val,x∈support i:=by
    have hq:q.val∈P0:=(Finset.mem_filter.mp q.property).1
    unfold P0 actualGeneratedPhysicalComponentPacket432 at hq
    exact (Finset.mem_filter.mp hq).2
  let markKey(q:↥(flaggedOutputSet X P0)):=Classical.choose (hex q)
  exact actualGeneratedPhysicalMarkedPacketOwnedLocal432 X L Sf Sn r (by linarith) P0 _
    (actualGeneratedPhysicalMarkedIncidentOwnersInComponent432 X L Sf Sn r hr P0 support ownerKey markKey comp hOwnerHalo
      (fun q=>(Classical.choose_spec (hex q)).2) (fun q=>(Classical.choose_spec (hex q)).1))
end
end XuGap.ActualOutputBadMagnitudeCoverage851
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualGeneratedPhysicalMarkedIncidentOwnersInComponent432
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualGeneratedPhysicalFaceIncidentDist432
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualGeneratedPhysicalComponentPacketOwned432
