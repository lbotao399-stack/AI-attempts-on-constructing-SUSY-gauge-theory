import ActualIntrinsicMandatoryHaloHitJan02
import ActualCorrectedRegionGuardPacketJan02

/-! Per-raw-seed exact candidate footprint of the mandatory
identity region. The genuine nonregional physical reads must
lie in the original H500; the actual region boundary queries
then give the exact additional support, no enlarged no-hit ball. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCorrectedOwnerBoundaryReplayJan02
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(r:ℝ)
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
local notation "sites"=>actualCorrectedPossibleSeedSitesJan02 X L (id:NativeSite M.val→NativeSite M.val)
local notation "boundary" C=>actualOwnerBoundaryQueryJan02 (actualPotentialFullOwnerAdjJan02 sites r) C

def actualIntrinsicRawOwnerHaloJan02(C:Finset RawSeed):Finset (NativeSite M.val):=
  C.biUnion (originalFullSeedHalo851 sites r)

def actualIntrinsicRegionBoundaryFootprintJan02(C:Finset RawSeed):Finset (NativeSite M.val):=
  actualRegionQuerySupportJan02 X L (boundary C)∪
    (actualOldPhysicalLinkEndpoints432 (actualRegionQueryHeldJan02 (boundary C))).image toNativeSite

def actualIntrinsicMandatorySeedIdentityFootprintJan02(s:RawSeed):Finset (NativeSite M.val):=
  originalFullSeedHalo851 sites r s∪actualIntrinsicRegionBoundaryFootprintJan02 X L r {s}

/-- A typed query superset preserves the original region
boundary's true physical support and held Bad endpoints. -/
theorem actualIntrinsicRegionBoundaryFootprintSubsetJan02(C Q:Finset RawSeed)
    (h:boundary C⊆Q):
    actualIntrinsicRegionBoundaryFootprintJan02 X L r C⊆
      actualRegionQuerySupportJan02 X L Q∪
        (actualOldPhysicalLinkEndpoints432 (actualRegionQueryHeldJan02 Q)).image toNativeSite:=by
  unfold actualIntrinsicRegionBoundaryFootprintJan02
  apply Finset.union_subset_union
  · unfold actualRegionQuerySupportJan02
    exact Finset.biUnion_subset_biUnion_of_subset_left _ h
  · apply Finset.image_subset_image
    unfold actualOldPhysicalLinkEndpoints432
    apply Finset.biUnion_subset_biUnion_of_subset_left
    unfold actualRegionQueryHeldJan02
    apply Finset.biUnion_subset_biUnion_of_subset_left
    unfold actualRegionQueriedBadSitesJan02
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp hx).2⟩

/-- Exact additive boundary and H500 support. The face raw V
read endpoints are part of the same direct held graph packet. -/
theorem actualIntrinsicRegionBoundaryFootprintUnionJan02(C:Finset RawSeed):
    actualIntrinsicRegionBoundaryFootprintJan02 X L r C=
    C.biUnion (fun s=>actualIntrinsicRegionBoundaryFootprintJan02 X L r {s}):=by
  classical
  unfold actualIntrinsicRegionBoundaryFootprintJan02 actualRegionQuerySupportJan02
    actualRegionQueryHeldJan02 actualRegionQueriedBadSitesJan02 actualOldPhysicalLinkEndpoints432
  rw [actualOwnerBoundaryQueryUnionJan02]
  ext x
  simp [Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter]
  aesop

theorem actualIntrinsicMandatoryIdentityFootprintUnionJan02(C:Finset RawSeed):
    actualIntrinsicRawOwnerHaloJan02 X L r C∪actualIntrinsicRegionBoundaryFootprintJan02 X L r C=
    C.biUnion (actualIntrinsicMandatorySeedIdentityFootprintJan02 X L r):=by
  classical
  rw [actualIntrinsicRegionBoundaryFootprintUnionJan02]
  unfold actualIntrinsicRawOwnerHaloJan02 actualIntrinsicMandatorySeedIdentityFootprintJan02
  ext x
  simp only [Finset.mem_union,Finset.mem_biUnion]
  aesop

/-- The actual fixed deterministic hit predicate on the complete
potential raw seed universe. Positive candidates outside the
local owner union are absent in a genuine complete component;
nearby but truly non-hitting seeds are not queried here. -/
def actualIntrinsicMandatoryIdentityHitQueryJan02(Y:Finset (NativeSite M.val)):Finset RawSeed:=by
  classical
  exact Finset.univ.filter (fun s=>¬Disjoint (actualIntrinsicMandatorySeedIdentityFootprintJan02 X L r s) Y)

theorem actualIntrinsicMandatoryIdentityHitQueryMemJan02(Y:Finset (NativeSite M.val))(s:RawSeed):
    s∈actualIntrinsicMandatoryIdentityHitQueryJan02 X L r Y↔
    ∃x∈actualIntrinsicMandatorySeedIdentityFootprintJan02 X L r s,x∈Y:=by
  classical
  simp only [actualIntrinsicMandatoryIdentityHitQueryJan02,Finset.mem_filter,
    Finset.mem_univ,true_and,Finset.disjoint_left]
  push_neg
  rfl

theorem actualIntrinsicMandatoryIdentityNoHitOwnerJan02(C:Finset RawSeed)(Y:Finset (NativeSite M.val)):
    Disjoint (actualIntrinsicRawOwnerHaloJan02 X L r C∪actualIntrinsicRegionBoundaryFootprintJan02 X L r C) Y↔
    Disjoint C (actualIntrinsicMandatoryIdentityHitQueryJan02 X L r Y):=by
  classical
  rw [actualIntrinsicMandatoryIdentityFootprintUnionJan02]
  simp only [Finset.disjoint_left,Finset.mem_biUnion,actualIntrinsicMandatoryIdentityHitQueryMemJan02]
  constructor
  · intro h s hs
    rintro ⟨x,hx,hy⟩
    exact h ⟨s,hs,hx⟩ hy
  · intro h x hx hy
    obtain ⟨s,hs,hsx⟩:=hx
    exact h hs ⟨x,hsx,hy⟩

end
end Step17Source.Occupied.Marked
