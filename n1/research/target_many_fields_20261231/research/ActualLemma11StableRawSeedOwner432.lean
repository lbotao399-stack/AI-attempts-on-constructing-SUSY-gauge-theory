import ActualLemma11PhysicalSeedFlagsAndKIncidence432

/-! Stable actual B label identity across direct local and assembled
global selected seed universes. Use raw typed member set, not a
ConnectedComponent object from a different subtype. All H500 halos
of raw labels are their literal projected seed sites and fixed metric. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualChosenSeedSector851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSeedOwnerCardinality851 XuGap.NativeSchwartz
open scoped BigOperators
variable {F B : Type}[DecidableEq F][DecidableEq B]
variable (m:ℕ)[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

abbrev ActualRawSeed (F B : Type) (m : ℕ):=F⊕(B⊕NativeSite m)
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite m))
abbrev ActualSelectedRawSeed:=actualChosenSeeds Sf Sn Bad
variable (rawSites:ActualRawSeed F B m→Finset (NativeSite m))(r:ℝ)
def actualRawSelectedSites (s:ActualSelectedRawSeed m Sf Sn Bad):Finset (NativeSite m):=
  rawSites s.1

abbrev ActualRawOwner:=originalFullSeedComponent851 (actualRawSelectedSites m Sf Sn Bad rawSites) r
local instance : DecidableEq (ActualRawOwner m Sf Sn Bad rawSites r):=Classical.decEq _

/-- Stable ID of one actual full B owner. This raw typed seed bank
has the same type for ALL local/full sectors; owner quotient does not. -/
def actualRawOwnerID (c:ActualRawOwner m Sf Sn Bad rawSites r):Finset (ActualRawSeed F B m):=
  (nativeOwnerSeeds (actualRawSelectedSites m Sf Sn Bad rawSites) r c).image Subtype.val

theorem actualRawOwnerID_mem (c:ActualRawOwner m Sf Sn Bad rawSites r)
    (s:ActualSelectedRawSeed m Sf Sn Bad):
    s.1∈actualRawOwnerID m Sf Sn Bad rawSites r c↔
    originalFullSeedOwner851 (actualRawSelectedSites m Sf Sn Bad rawSites) r s=c:=by
  classical
  constructor
  · intro h
    obtain ⟨u,hu,he⟩:=Finset.mem_image.mp h
    have e:u=s:=Subtype.ext he
    subst u
    exact (nativeOwnerMembership _ _ _ _).mp hu
  · intro h
    exact Finset.mem_image.mpr ⟨s,(nativeOwnerMembership _ _ _ _).mpr h,rfl⟩

theorem actualRawOwnerID_injective_on_owners
    (c d:ActualRawOwner m Sf Sn Bad rawSites r)
    (hc:∃s,originalFullSeedOwner851 (actualRawSelectedSites m Sf Sn Bad rawSites) r s=c)
    (he:actualRawOwnerID m Sf Sn Bad rawSites r c=actualRawOwnerID m Sf Sn Bad rawSites r d):c=d:=by
  obtain ⟨s,hs⟩:=hc
  have h: s.1∈actualRawOwnerID m Sf Sn Bad rawSites r c:=
    (actualRawOwnerID_mem m Sf Sn Bad rawSites r c s).mpr hs
  rw [he] at h
  exact hs.symm.trans ((actualRawOwnerID_mem m Sf Sn Bad rawSites r d s).mp h)

/-- The raw 500r halo of a literal seed is independent of which local
selected subtype houses it; there is no owner ID in this formula. -/
def actualRawSeedHalo (s:ActualRawSeed F B m):Finset (NativeSite m):=by
  classical
  exact Finset.univ.filter (fun x=>∃ y∈rawSites s,dist x y≤500*r)

theorem actualRawSeedHalo_selected (s:ActualSelectedRawSeed m Sf Sn Bad):
    originalFullSeedHalo851 (actualRawSelectedSites m Sf Sn Bad rawSites) r s=
      actualRawSeedHalo m rawSites r s.1:=by
  rfl

/-- Direct local B member-set class, viewed in the assembled literal
selected seed bank. The owner p encodes each actual local raw member
set; graph connectivity inside classes is checked on local halos. -/
def actualDirectBID {C : Type}(p:ActualSelectedRawSeed m Sf Sn Bad→C)(c:C):
    Finset (ActualRawSeed F B m):=by
  classical
  exact (Finset.univ.filter (fun s=>p s=c)).image Subtype.val

def actualDirectBHalo {C : Type}(p:ActualSelectedRawSeed m Sf Sn Bad→C)(c:C):
    Finset (NativeSite m):=
  (actualDirectBID m Sf Sn Bad p c).biUnion (actualRawSeedHalo m rawSites r)

/-- Exact full owner matching for disjoint direct B classes on the
actual assembled seed union. No subtraction of old owner halos.
The actual graph in local connectivity is the literal H500 graph;
an inclusion of local raw vertices preserves adjacency. -/
theorem actualDirectBReachability {C : Type}(p:ActualSelectedRawSeed m Sf Sn Bad→C)
    (hConn:∀i j,p i=p j→
      (XuGap.mixedPackingGraph944 (originalFullSeedHalo851
        (actualRawSelectedSites m Sf Sn Bad rawSites) r)).Reachable i j)
    (hDisj:∀c d,c≠d→Disjoint (actualDirectBHalo m Sf Sn Bad rawSites r p c)
      (actualDirectBHalo m Sf Sn Bad rawSites r p d)):
    ∀i j,p i=p j↔(XuGap.mixedPackingGraph944 (originalFullSeedHalo851
        (actualRawSelectedSites m Sf Sn Bad rawSites) r)).Reachable i j:=by
  classical
  apply XuGap.mixedPackingPartitionUnique944 _ p hConn
  intro c d hne
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i,hi,hxi⟩:=hx
  obtain ⟨j,hj,hxj⟩:=hy
  exact (Finset.disjoint_left.mp (hDisj c d hne))
    (Finset.mem_biUnion.mpr ⟨i.1,
      Finset.mem_image.mpr ⟨i,by simp [hi],rfl⟩,by simpa [actualRawSeedHalo_selected] using hxi⟩)
    (Finset.mem_biUnion.mpr ⟨j.1,
      Finset.mem_image.mpr ⟨j,by simp [hj],rfl⟩,by simpa [actualRawSeedHalo_selected] using hxj⟩)

/-- A local B raw seed ID equals the full owner raw seed ID exactly,
even though the local/full quotient objects have different carriers. -/
theorem actualDirectBID_eq_owner {C : Type}(p:ActualSelectedRawSeed m Sf Sn Bad→C)
    (hp:∀i j,p i=p j↔(XuGap.mixedPackingGraph944 (originalFullSeedHalo851
        (actualRawSelectedSites m Sf Sn Bad rawSites) r)).Reachable i j)
    (i:ActualSelectedRawSeed m Sf Sn Bad):
    actualDirectBID m Sf Sn Bad p (p i)=actualRawOwnerID m Sf Sn Bad rawSites r
      (originalFullSeedOwner851 (actualRawSelectedSites m Sf Sn Bad rawSites) r i):=by
  classical
  ext k
  constructor
  · intro hk
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
    have hpi:p j=p i:=(Finset.mem_filter.mp hj).2
    exact (actualRawOwnerID_mem m Sf Sn Bad rawSites r _ j).mpr
      (SimpleGraph.ConnectedComponent.sound ((hp j i).mp hpi))
  · intro hk
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
    have hj':originalFullSeedOwner851 (actualRawSelectedSites m Sf Sn Bad rawSites) r j=
      originalFullSeedOwner851 (actualRawSelectedSites m Sf Sn Bad rawSites) r i:=
      (nativeOwnerMembership _ _ _ _).mp hj
    have hpi:p j=p i:=(hp j i).mpr (SimpleGraph.ConnectedComponent.exact hj')
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpi⟩,rfl⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualRawOwnerID_mem
#print axioms Step17Source.Occupied.HardTwo.actualRawOwnerID_injective_on_owners
#print axioms Step17Source.Occupied.HardTwo.actualDirectBID_eq_owner
