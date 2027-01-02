import ActualIntrinsicCorrectedAssignmentQueryJan02
import ActualCorrectedRegionGuardPacketJan02

/-! Literal assignment/region shadow operand site incidence.
This packet uses the exact existing selected original path
operands, not a reverse traversal of a final raw graph.
Every possible queried typed seed contributes all of its
true native incident sites, whether selected or absent.
No raw/Z coordinate or multiplicity is added. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
local notation "Stored"=>ActualMidStoredLink432 N
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
variable [LinearOrder Y]
variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(cutN:Paper.Lattice N)(b:ℕ)
local notation "sites"=>actualCorrectedPossibleSeedSitesJan02 X L (id:Y→Y)

/-- Generic literal typed query union used by both exact
actual master and direct intrinsic source pregraph support.
This does not mention an independently rebuilt graph. -/
theorem actualIntrinsicTypedQueryPhysicalSiteMemJan02
    (Q:Finset RawSeed){s:RawSeed}(hs:s∈Q){x:Y}(hx:x∈sites s):
    x∈actualRegionQuerySupportJan02 X L Q:=by
  classical
  exact Finset.mem_biUnion.mpr ⟨s,hs,hx⟩

/-- Exact actual selected shadow queries from the original
assignment and hybrid stored-link operand lists. Repeated
operands remain in the original numerical path; only this
site-only incidence register takes a finite union. -/
def actualIntrinsicSelectedShadowSeedQueryJan02
    (assignment:List (Link N.val))(region:List Stored):Finset RawSeed:=
  actualIntrinsicAssignmentOperandsSeedQueriesJan02 X L cutN b assignment∪
    actualIntrinsicRegionStoredSeedQueriesJan02 cutN X L b region

def actualIntrinsicSelectedShadowSiteSupportJan02
    (assignment:List (Link N.val))(region:List Stored):Finset Y:=
  actualRegionQuerySupportJan02 X L
    (actualIntrinsicSelectedShadowSeedQueryJan02 X L cutN b assignment region)

def actualIntrinsicSelectedShadowSiteReadsJan02
    (assignment:List (Link N.val))(region:List Stored):List Read:=
  actualRegionQuerySiteReadsJan02 X L
    (actualIntrinsicSelectedShadowSeedQueryJan02 X L cutN b assignment region)

/-- Every actual possible seed read has its full incidence
registered DIRECTLY, before computing components. This does
not require inferring assignment operands from numeric or
repair reads after the graph has already been built. -/
theorem actualIntrinsicSelectedShadowSitesJan02
    (assignment:List (Link N.val))(region:List Stored)
    {s:RawSeed}(hs:s∈actualIntrinsicSelectedShadowSeedQueryJan02 X L cutN b assignment region)
    {x:Y}(hx:x∈sites s):
    x∈actualIntrinsicSelectedShadowSiteSupportJan02 X L cutN b assignment region:=by
  classical
  exact Finset.mem_biUnion.mpr ⟨s,hs,hx⟩

theorem actualIntrinsicSelectedShadowSiteReadMemJan02
    (assignment:List (Link N.val))(region:List Stored)
    {s:RawSeed}(hs:s∈actualIntrinsicSelectedShadowSeedQueryJan02 X L cutN b assignment region)
    {x:Y}(hx:x∈sites s):
    ActualOldPhysicalRead432.coarseSite (fromNativeSite x)∈
      actualIntrinsicSelectedShadowSiteReadsJan02 X L cutN b assignment region:=by
  classical
  unfold actualIntrinsicSelectedShadowSiteReadsJan02 actualRegionQuerySiteReadsJan02
  apply List.mem_map.mpr
  exact ⟨x,by
    simpa using actualIntrinsicSelectedShadowSitesJan02 X L cutN b assignment region hs hx,rfl⟩

/-- At the primitive actual original assignment site callback,
every possible queried seed incident site is already a
literal coarseSite read. No auxiliary query changes the
actual physical coordinate set. -/
theorem actualIntrinsicAssignmentPrimitiveSiteReadMemJan02
    (e:Link N.val){s:RawSeed}
    (hs:s∈actualIntrinsicAssignmentSeedQueryJan02 X L cutN b e)
    {x:Y}(hx:x∈sites s):
    ActualOldPhysicalRead432.coarseSite (fromNativeSite x)∈
      actualIntrinsicAssignmentSiteReadsJan02 X L cutN b e:=by
  classical
  unfold actualIntrinsicAssignmentSiteReadsJan02 actualRegionStoredPadQuerySiteReadsJan02
    actualRegionQuerySiteReadsJan02 actualIntrinsicAssignmentSeedQueryJan02 at *
  apply List.mem_map.mpr
  exact ⟨x,by simpa using (Finset.mem_biUnion.mpr ⟨s,hs,hx⟩:
    x∈actualRegionQuerySupportJan02 X L
      (actualCorrectedPadSeedQueryJan02 X L cutN b id
        (actualIntrinsicAssignmentStoredJan02 cutN e))),rfl⟩

theorem actualIntrinsicRegionPrimitiveSiteReadMemJan02
    (e:Stored){s:RawSeed}
    (hs:s∈actualCorrectedPadSeedQueryJan02 X L cutN b id e)
    {x:Y}(hx:x∈sites s):
    ActualOldPhysicalRead432.coarseSite (fromNativeSite x)∈
      actualRegionStoredPadQuerySiteReadsJan02 X L cutN b e:=by
  classical
  unfold actualRegionStoredPadQuerySiteReadsJan02 actualRegionQuerySiteReadsJan02
  apply List.mem_map.mpr
  exact ⟨x,by simpa using (Finset.mem_biUnion.mpr ⟨s,hs,hx⟩:
    x∈actualRegionQuerySupportJan02 X L (actualCorrectedPadSeedQueryJan02 X L cutN b id e)),rfl⟩

/-- Any exact physical source branch carrying this deterministic
site-only metadata has the required joining source incidence.
Do not infer a new graph support from a merely coincident
numerical path; attach it to the same selected key before fit. -/
theorem actualIntrinsicSelectedShadowSupportSupersetJan02
    (assignment:List (Link N.val))(region:List Stored)(base:Finset Y)
    {s:RawSeed}(hs:s∈actualIntrinsicSelectedShadowSeedQueryJan02 X L cutN b assignment region):
    sites s⊆base∪actualIntrinsicSelectedShadowSiteSupportJan02 X L cutN b assignment region:=by
  intro x hx
  exact Finset.mem_union_right _ (actualIntrinsicSelectedShadowSitesJan02 X L cutN b assignment region hs hx)

end
end Step17Source.Occupied.Marked
