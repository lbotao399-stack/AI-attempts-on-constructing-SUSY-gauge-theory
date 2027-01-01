import ActualOccupiedInstructionRecordReadGeometry432

/-! Bind complete selected physical repair-record center lists to
actual instruction color/auxiliary owner masks. Every original
record read window is generated literally; distinct true graph
components imply >3hr center separation, >hr all color reads, and
disjoint scaled auxiliary windows. No arbitrary site owner choice
on unused instruction positions. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairInstructionOrbit851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {n:ℕ}[NeZero n]
local instance : NeZero (384*n):=⟨by have h:=NeZero.ne n;omega⟩
variable {V C:Type*}[Fintype V][Fintype C][DecidableEq C]
variable (D:V→ActualOutputDecoratedRead N M)(π:NativeSite n→NativeSite M.val)
variable (owner:V→C)
variable (centers:V→Finset Index)

/-- Literal instruction record centers supplied by the actual repair
determination closure on its own lattice, not merely original root. -/
def actualRecordCentresNative (v:V):Finset (NativeSite n):=
  (centers v).image (nativeDisplacement (n:=n))

def actualRecordComponentCentres (c:C):Finset Index:=by
  classical
  exact (Finset.univ.filter (fun v=>owner v=c)).biUnion centers

def actualRecordComponentColorReads (r:ℕ)(c:C):Finset (NativeSite n):=
  (actualRecordComponentCentres owner centers c).biUnion (actualInstructionColorRecordSites (n:=n) r)

def actualRecordComponentAuxReads (r:ℕ)(c:C):Finset (Site (384*n)):=
  (actualRecordComponentCentres owner centers c).biUnion (actualInstructionAuxRecordSites (n:=n) r)

/-- Two actual component centers truly separated before projection by
the original complete read geometry/halo. -/
theorem actualRecordCentreSeparation
    (r:ℕ)(hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hHalo:∀v,(actualInstructionReadHalo (actualRecordCentresNative (n:=n) centers) (3*384*r) v).image π
      ⊆projectedDecoratedSupport N M L cutN (D v))
    (c d:C)(hne:c≠d)(x y:Index)
    (hx:x∈actualRecordComponentCentres owner centers c)
    (hy:y∈actualRecordComponentCentres owner centers d):
    3*384*r<nativeSupDist (nativeDisplacement (n:=n) x) (nativeDisplacement (n:=n) y):=by
  classical
  obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨u,hu,hy⟩:=Finset.mem_biUnion.mp hy
  have hnv:¬(actualProjectedDecoratedComponents N M L cutN D).Reachable v u:=by
    intro h
    exact hne ((Finset.mem_filter.mp hv).2.symm.trans (((hp v u).mpr h).trans (Finset.mem_filter.mp hu).2))
  exact actualInstructionDistinctComponentSeparated N M L cutN D π
    (actualRecordCentresNative (n:=n) centers) (3*384*r) hHalo v u hnv _ _
    (Finset.mem_image.mpr ⟨x,hx,rfl⟩) (Finset.mem_image.mpr ⟨y,hy,rfl⟩)

theorem actualRecordColorGroupsSeparated
    (r:ℕ)(hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hHalo:∀v,(actualInstructionReadHalo (actualRecordCentresNative (n:=n) centers) (3*384*r) v).image π
      ⊆projectedDecoratedSupport N M L cutN (D v))
    (c d:C)(hne:c≠d)(x y:NativeSite n)
    (hx:x∈actualRecordComponentColorReads (n:=n) owner centers r c)
    (hy:y∈actualRecordComponentColorReads (n:=n) owner centers r d):
    384*r<nativeSupDist x y:=by
  classical
  obtain ⟨a,ha,hx⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨b,hb,hy⟩:=Finset.mem_biUnion.mp hy
  exact actualColorRecordSeparated r a b x y
    (actualRecordCentreSeparation N M L cutN D π owner centers r hp hHalo c d hne a b ha hb) hx hy

theorem actualRecordAuxGroupsDisjoint
    (r:ℕ)(hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hHalo:∀v,(actualInstructionReadHalo (actualRecordCentresNative (n:=n) centers) (3*384*r) v).image π
      ⊆projectedDecoratedSupport N M L cutN (D v))
    (c d:C)(hne:c≠d):
    Disjoint (actualRecordComponentAuxReads (n:=n) owner centers r c)
      (actualRecordComponentAuxReads (n:=n) owner centers r d):=by
  classical
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨a,ha,hz⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨b,hb,hz'⟩:=Finset.mem_biUnion.mp hz'
  exact (Finset.disjoint_left.mp (actualAuxRecordSeparated r a b
    (actualRecordCentreSeparation N M L cutN D π owner centers r hp hHalo c d hne a b ha hb))) hz hz'

/-- Actual unique color-site reading component; no owner for unused
site. This mask is computed from the selected physical read roster,
not independent random label or branch tag. -/
def actualColorComponentMask (r:ℕ)(x:NativeSite n):Option C:=by
  classical
  exact if h:∃c,x∈actualRecordComponentColorReads (n:=n) owner centers r c
    then some (Classical.choose h) else none

def actualAuxComponentMask (r:ℕ)(x:Site(384*n)):Option C:=by
  classical
  exact if h:∃c,x∈actualRecordComponentAuxReads (n:=n) owner centers r c
    then some (Classical.choose h) else none

theorem actualColorComponentMask_mem
    (r:ℕ)(hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hHalo:∀v,(actualInstructionReadHalo (actualRecordCentresNative (n:=n) centers) (3*384*r) v).image π
      ⊆projectedDecoratedSupport N M L cutN (D v))
    (x:NativeSite n)(c:C)(hx:x∈actualRecordComponentColorReads (n:=n) owner centers r c):
    actualColorComponentMask owner centers r x=some c:=by
  classical
  unfold actualColorComponentMask
  rw [dif_pos ⟨c,hx⟩]
  congr 1
  by_contra hn
  have hb:=Classical.choose_spec (show ∃d,x∈actualRecordComponentColorReads (n:=n) owner centers r d from ⟨c,hx⟩)
  have hs:=actualRecordColorGroupsSeparated N M L cutN D π owner centers r hp hHalo _ c hn x x hb hx
  rw [XuGap.ActualGeneratedSeedGeometry851.nativeSupSelf] at hs
  omega

theorem actualAuxComponentMask_mem
    (r:ℕ)(hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hHalo:∀v,(actualInstructionReadHalo (actualRecordCentresNative (n:=n) centers) (3*384*r) v).image π
      ⊆projectedDecoratedSupport N M L cutN (D v))
    (x:Site(384*n))(c:C)(hx:x∈actualRecordComponentAuxReads (n:=n) owner centers r c):
    actualAuxComponentMask owner centers r x=some c:=by
  classical
  unfold actualAuxComponentMask
  rw [dif_pos ⟨c,hx⟩]
  congr 1
  by_contra hn
  have hb:=Classical.choose_spec (show ∃d,x∈actualRecordComponentAuxReads (n:=n) owner centers r d from ⟨c,hx⟩)
  exact (Finset.disjoint_left.mp (actualRecordAuxGroupsDisjoint N M L cutN D π owner centers r hp hHalo _ c hn)) hb hx

/-- Actual displacement-cycle mask is a site mask in actual cycle
order; no independent assigned owner to a cycle letter. -/
def actualPhysicalCycleMask (r:ℕ)(v:RecordDisplacement(384*r))
    (c:DisplacementCycle (n:=n) v.val.val)(i:Fin(cyclePeriod (n:=n) v.val.val)):Option C:=
  actualColorComponentMask owner centers r (cycleEquiv v.val.val (c,i))

/-- Consecutive observed actual cycle positions cannot carry different
component masks, because the actual bounded physical displacement
is ≤hr. This is the true supplier for available cyclic transition cuts. -/
theorem actualPhysicalCycleMaskAdjacent
    (r:ℕ)(hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hHalo:∀v,(actualInstructionReadHalo (actualRecordCentresNative (n:=n) centers) (3*384*r) v).image π
      ⊆projectedDecoratedSupport N M L cutN (D v))
    (v:RecordDisplacement(384*r))(c:DisplacementCycle (n:=n) v.val.val)
    (i:Fin(cyclePeriod (n:=n) v.val.val))(a b:C)
    (ha:actualPhysicalCycleMask owner centers r v c i=some a)
    (hb:actualPhysicalCycleMask owner centers r v c (cycleNext v.val.val i)=some b):
    a=b:=by
  classical
  let x:=cycleEquiv v.val.val (c,i)
  let y:=cycleEquiv v.val.val (c,cycleNext v.val.val i)
  have hread:∀x a,actualColorComponentMask owner centers r x=some a→
      x∈actualRecordComponentColorReads (n:=n) owner centers r a:=by
    intro x a h
    unfold actualColorComponentMask at h
    split at h
    · rename_i he
      have hE:Classical.choose he=a:=Option.some.inj h
      exact hE ▸ Classical.choose_spec he
    · contradiction
  by_contra hn
  have hs:=actualRecordColorGroupsSeparated N M L cutN D π owner centers r hp hHalo a b hn x y
    (hread x a ha) (hread y b hb)
  have hd:nativeSupDist x y≤384*r:=by
    apply Nat.find_min' (existsRadius x y)
    exact ⟨v.val.val,(actualCycleNext v.val.val c i).symm,v.val.property⟩
  omega

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPhysicalCycleMaskAdjacent
#print axioms Step17Source.Occupied.HardTwo.actualAuxComponentMask_mem
