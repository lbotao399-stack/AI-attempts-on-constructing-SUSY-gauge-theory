import ActualIntrinsicFamilyPrimarySectorJan02
import ActualIntrinsicQueriedRegionOwnerJan02
import ActualIntrinsicLocalSeedCompletionJan02

/-! Exact raw H500 owner reassembly under the actual compatible family.
Each selected local raw owner is a genuine original induced-graph
component of its canonical all-Bad local seed completion. Its original
internal connectivity survives the union. Any outside-family H500
neighbor would have a common original halo site, violating true
component support disjointness. Inside-family adjacency is governed
by the same original local owner. No global admitted completion or
outside numerical factor is used. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCorrectedOwnerBoundaryReplayJan02
noncomputable section
variable {N M:ℕ+}{Label:Type}[DecidableEq Label]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(r:ℝ)
local notation "sites"=>actualCorrectedPossibleSeedSitesJan02 Xseed L (id:Y→Y)
local notation "adj"=>actualPotentialFullOwnerAdjJan02 sites r
local notation "Foot"=>actualIntrinsicMandatorySeedIdentityFootprintJan02 Xseed L r
variable (family:Finset Label)(owners:Label→Finset (Finset RawSeed))(localA:Label→Finset RawSeed)
variable (X:Label→Finset Y)
local notation "own" l=>(owners l).biUnion id
local notation "G"=>actualIntrinsicFamilyOwnUnionJan02 family (fun l=>own l)
variable (hLocal:∀l∈family,∀O∈owners l,∀s∈O,
  actualIntrinsicOwnerPresenceJan02 adj (localA l) O s)
variable (hNonempty:∀l∈family,∀O∈owners l,O.Nonempty)
variable (hFoot:∀l∈family,∀s∈own l,Foot s⊆X l)
variable (hSep:∀l∈family,∀l'∈family,l≠l'→Disjoint (X l) (X l'))

/-- An actual selected seed of any true local owner belongs to the
literal local canonical sector, not just to a symbolic raw label. -/
theorem actualIntrinsicFamilyLocalOwnSubsetJan02(l:Label)(hl:l∈family):
    own l⊆localA l:=by
  intro s hs
  obtain ⟨O,hO,hs⟩:=Finset.mem_biUnion.mp hs
  exact (hLocal l hl O hO s hs).2.2.1 hs

/-- Actual original local owner is the same exact raw component in
the reassembled full primary sector. No extra halo graph is needed. -/
theorem actualIntrinsicFamilyGlobalOwnerExactJan02
    (l:Label)(hl:l∈family)(O:Finset RawSeed)(hO:O∈owners l)(s:RawSeed)(hs:s∈O):
    actualOwnerRawKeysJan02 adj G s=O:=by
  classical
  have hp:actualIntrinsicOwnerPresenceJan02 adj G O s:=by
    refine ⟨hs,(hLocal l hl O hO s hs).2.1,?_,?_⟩
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_biUnion.mpr ⟨O,hO,hx⟩⟩
    · intro x hx y hadj hy
      obtain ⟨l',hl',hy'⟩:=Finset.mem_biUnion.mp hy
      by_cases he:l=l'
      · subst l'
        exact (hLocal l hl O hO s hs).2.2.2 x hx y hadj
          (actualIntrinsicFamilyLocalOwnSubsetJan02 Xseed L r family owners localA hLocal l hl hy')
      · obtain ⟨z,hz⟩:=Finset.not_disjoint_iff_nonempty_inter.mp hadj.2
        obtain ⟨hx',hy''⟩:=Finset.mem_inter.mp hz
        exfalso
        exact Finset.disjoint_left.mp (hSep l hl l' hl' he)
          (hFoot l hl x (Finset.mem_biUnion.mpr ⟨O,hO,hx⟩) (Finset.mem_union_left _ hx'))
          (hFoot l' hl' y hy' (Finset.mem_union_left _ hy''))

  exact ((actualIntrinsicOwnerPresenceIffJan02 adj G O s).mp hp).2

/-- The full original global owner raw-key roster is exactly the
union of the actual selected local mandatory owner keys. This is the
Bset coverage/bijection needed by the actual full global header. -/
theorem actualIntrinsicFamilyGlobalOwnerRosterExactJan02:
    (Finset.univ:Finset ↥G).image (fun s=>actualOwnerRawKeysJan02 adj G s.val)=
      family.biUnion owners:=by
  classical
  ext O
  constructor
  · intro hO
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hO
    obtain ⟨l,hl,hs⟩:=Finset.mem_biUnion.mp s.property
    obtain ⟨O,hO,hs⟩:=Finset.mem_biUnion.mp hs
    rw [actualIntrinsicFamilyGlobalOwnerExactJan02 Xseed L r family owners localA X hLocal hFoot hSep
      l hl O hO s.val hs]
    exact Finset.mem_biUnion.mpr ⟨l,hl,hO⟩
  · intro hO
    obtain ⟨l,hl,hO⟩:=Finset.mem_biUnion.mp hO
    obtain ⟨s,hs⟩:=hNonempty l hl O hO
    have hG:s∈G:=Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_biUnion.mpr ⟨O,hO,hs⟩⟩
    exact Finset.mem_image.mpr ⟨⟨s,hG⟩,Finset.mem_univ _,
      actualIntrinsicFamilyGlobalOwnerExactJan02 Xseed L r family owners localA X hLocal hFoot hSep
        l hl O hO s hs⟩

end
end Step17Source.Occupied.Marked
