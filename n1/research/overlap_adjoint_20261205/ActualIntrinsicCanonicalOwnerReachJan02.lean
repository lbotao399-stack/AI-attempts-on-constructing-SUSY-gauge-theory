import ActualIntrinsicOwnerChartJan02
import ActualIntrinsicQueriedRegionOwnerJan02

/-! Actual original owner fibers are exact induced-graph components in the canonical seed sector. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualChosenSeedSector851 XuGap.ActualOutputBadMagnitudeCoverage851
open XuGap.ActualCorrectedOwnerBoundaryReplayJan02
open XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedComponentIntegrated851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualSixPhysicalRows851
open XuGap.ActualOldReversePhysicalOwnerGeometryValues432 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedMandatorySplit851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read I J K:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J][DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "P"=>S.template
local notation "C"=>P.common
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)
variable (q:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (r:ℝ)(UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (raw:Finset (Link N.val))(colored:Finset (Link N.val×Fin 3))
variable (y:ℝ)(hy:0<y)
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "Cc"=>RegisteredFace M.val
local notation "Ccpl"=>RegisteredComplement M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "RawSeed"=>F⊕(B⊕NativeSite M.val)
local notation "X"=>actualExplicitCopiedInputQJan02 P V v cut Qcopy actualFirstIdentityChannel432
local notation "Bad"=>actualOutputBadSites X
local notation "Seed"=>↥(actualChosenSeeds q.fineYes q.noiseYes Bad)
local notation "sites"=>generatedSeedSites X C.gaugeStep.L (id:NativeSite M.val→NativeSite M.val)
  q.fineYes q.noiseYes Bad
local notation "Tree"=>S.tree
local notation "Owner"=>originalFullSeedComponent851 sites r
local notation "A"=>actualIntrinsicTraceChartJan02 P V T v cut Qcopy q r UF dchart cfrozen χfrozen raw colored y hy
local instance : DecidableEq Owner:=Classical.decEq _


local notation "Aseed"=>actualChosenSeeds q.fineYes q.noiseYes Bad
local notation "possible"=>actualCorrectedPossibleSeedSitesJan02 X C.gaugeStep.L (id:NativeSite M.val→NativeSite M.val)
local notation "adj"=>actualPotentialFullOwnerAdjJan02 possible r

/-- Every member of a true canonical owner has its entire raw owner
as its exact original H500 component. The original selected sites
are definitionally the potential physical sites on the subtype. -/
theorem actualIntrinsicCanonicalOwnerReachOfMemberJan02(o:Owner)(s:RawSeed)
    (hs:s∈actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r o):
    actualIntrinsicOwnerPresenceJan02 adj Aseed
      (actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r o) s:=by
  classical
  unfold actualIntrinsicCanonicalOwnerRawJan02 at hs
  obtain ⟨u,hu,hus⟩:=Finset.mem_image.mp hs
  have howner:originalFullSeedOwner851 sites r u=o:=(Finset.mem_filter.mp hu).2
  apply (actualIntrinsicOwnerPresenceIffJan02 adj Aseed _ s).mpr
  constructor
  · unfold actualIntrinsicCanonicalOwnerRawJan02
    exact Finset.mem_image.mpr ⟨u,hu,hus⟩
  · rw [←hus,←howner]
    -- Compare the original induced-graph connectivity, not an
    -- auxiliary selected-sector enumeration.
    symm
    unfold actualIntrinsicCanonicalOwnerRawJan02
    ext x
    rw [actualOwnerRawKeysMemJan02]
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩:=Finset.mem_image.mp hx
      have he:originalFullSeedOwner851 sites r u=originalFullSeedOwner851 sites r y:=
        (Finset.mem_filter.mp hy).2.symm
      have hr:= (actualPotentialOwnerReachEquivJan02 possible r Aseed u y).mp
        (SimpleGraph.ConnectedComponent.eq.mp he)
      exact hyx ▸ hr
    · intro hx
      let y:Seed:=⟨x,actualOwnerReachSelectedJan02 hx⟩
      have he:originalFullSeedOwner851 sites r u=originalFullSeedOwner851 sites r y:=
        SimpleGraph.ConnectedComponent.eq.mpr
          ((actualPotentialOwnerReachEquivJan02 possible r Aseed u y).mpr hx)
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩,rfl⟩

/-- The actual original owner roster is nonempty for each included
owner, since it is literally an image of original selected seeds. -/
theorem actualIntrinsicCanonicalActualOwnerNonemptyJan02(o:Owner)
    (ho:o∈Finset.univ.image (originalFullSeedOwner851 sites r)):
    (actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r o).Nonempty:=by
  classical
  obtain ⟨s,_,hs⟩:=Finset.mem_image.mp ho
  exact ⟨s.val,Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩⟩


/-- Every selected raw owner in the actual original owner image is
already an exact component of the union of selected local raw owners.
Discarding unrelated canonical outside Bad owner keys does not cut
or reconnect any one included true owner. -/
theorem actualIntrinsicCanonicalOwnerReachInSelectedUnionJan02
    (owned:Finset Owner)(keys:Finset (Finset RawSeed))
    (hexact:owned.image (actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r)=keys)
    (O:Finset RawSeed)(hO:O∈keys)(s:RawSeed)(hs:s∈O):
    actualIntrinsicOwnerPresenceJan02 adj (keys.biUnion id) O s:=by
  classical
  have hO':O∈owned.image (actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r):=
    hexact.symm ▸ hO
  obtain ⟨o,ho,he⟩:=Finset.mem_image.mp hO'
  have hoRaw:s∈actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r o:=he.symm ▸ hs
  have hlocal:=actualIntrinsicCanonicalOwnerReachOfMemberJan02 S V v cut Qcopy q r o s hoRaw
  rw [he] at hlocal
  refine ⟨hs,hlocal.2.1,?_,?_⟩
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨O,hO,hx⟩
  · intro x hx y hxy hy
    obtain ⟨Q,hQ,hyQ⟩:=Finset.mem_biUnion.mp hy
    have hQ':Q∈owned.image (actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r):=
      hexact.symm ▸ hQ
    obtain ⟨p,_,hp⟩:=Finset.mem_image.mp hQ'
    have hyp:y∈actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r p:=hp.symm ▸ hyQ
    have hpy:=actualIntrinsicCanonicalOwnerReachOfMemberJan02 S V v cut Qcopy q r p y hyp
    exact hlocal.2.2.2 x hx y hxy (hpy.2.2.1 hyp)

end
end Step17Source.Occupied.Marked
