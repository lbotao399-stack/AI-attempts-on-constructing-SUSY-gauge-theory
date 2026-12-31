import Step05ActualFirstRegisteredLocalOwnerLiveFinePr432
import ActualOldSignedBoxChosenOwner432
import Step05ActualFirstSignedTypedSeedCountLocalPayload432

/-! Actual first original Box strong source belongs to same inner
owner from true local live mandatory Pr. The physical signed
raw hard2 fine face or same selected soft noise bond maps to its
original identity label; no old numerical field imported. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
  XuGap.ActualAnchoredInnerChosenCount851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "H" => ActualFirstSignedChannel432
local notation "idH" => actualFirstIdentityChannel432
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(hr:0≤r)(A:ActualInnerComponent Sites r)
variable (o:originalFullSeedComponent851 Sites r)(hAo:A∈actualInnerOwnersOfFull Sites r o)(h:H)
local notation "AnchorF" => actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF (cutN+1) h
local notation "AnchorB" => fun b:RB=>actualOldSignedCoarseAnchor432 cutOut h b.1
variable (regular:Finset(Link (N*2).val))
local notation "Pr" => ActualFirstOriginalPhysicalPr432 N RF RB regular
local notation "kind" => actualFirstOriginalPrKind432 N regular
local notation "anchors" => actualFirstOriginalPrAnchors432 N M L (X idH) cutF cutN regular
local notation "queries" => generatedProfileRows Sites r o kind anchors
variable (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
variable (χ:ℝ→ℝ)(δ W0:ℝ)(hδ:0<δ)(hδt:2*δ≤1)(hW:0<W0)
  (ht:0<(X idH).t)(hχ:∀z,4≤z→χ z=0)


theorem actualFirstInnerChosenFinePrLive432
    (hProfile:∀f:RF,f∈Sf→profile (.inl f)=
      (largeProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (f:RF)(hf:.inl f∈payload Sf Sn Bad Sites r A):
    largeProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f))≠0:=by
  classical
  obtain ⟨s,hs,he⟩:=Finset.mem_map.mp hf
  change s.val=.inl f at he
  have hm:f∈Sf:=by have hh:=s.property;simpa [actualChosenSeeds,he] using hh
  let l:Pr:=.inl f
  let x:=compoundNativeParent N M L cutN (componentFineFace N M cutF X idH f).1
  have hx:x∈Sites s:=by simp [x,firstGeneratedSeedSites,he,firstFineIncident]
  have hxA:actualInnerMask Sites r A x=true:=
    (actualInnerMaskMem Sites r A x).mpr ⟨s,(Finset.mem_filter.mp hs).2,x,hx,
      by rw [dist_self];positivity⟩
  have hquery:l∈queries:=by
    unfold generatedProfileRows
    apply actualOldInnerNearbyMandatory432 Sites r A hr o hAo x x hxA kind anchors l
    · simpa [l,actualFirstOriginalPrAnchors432,firstGeneratedSeedSites,he] using hx
    · simp [l,actualFirstOriginalPrKind432,OriginalShortMandatoryKind851.radius]
      positivity
  intro hz
  exact hLive l hquery (by simp [l,hProfile f hm,hz])

theorem actualFirstInnerChosenNoisePrLive432
    (hProfile:∀b:RB,b∈Sn→profile (.inr (.inl b))=
      (largeProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ))
    (b:RB)(hb:.inr (.inl b)∈payload Sf Sn Bad Sites r A):
    largeProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b))≠0:=by
  classical
  obtain ⟨s,hs,he⟩:=Finset.mem_map.mp hb
  change s.val=.inr (.inl b) at he
  have hm:b∈Sn:=by have hh:=s.property;simpa [actualChosenSeeds,he] using hh
  let l:Pr:=.inr (.inl b)
  let x:=toNativeSite ((X idH).bond b).1
  have hx:x∈Sites s:=by simp [x,firstGeneratedSeedSites,he,physicalNoiseIncident]
  have hxA:actualInnerMask Sites r A x=true:=
    (actualInnerMaskMem Sites r A x).mpr ⟨s,(Finset.mem_filter.mp hs).2,x,hx,
      by rw [dist_self];positivity⟩
  have hquery:l∈queries:=by
    unfold generatedProfileRows
    apply actualOldInnerNearbyMandatory432 Sites r A hr o hAo x x hxA kind anchors l
    · simpa [l,actualFirstOriginalPrAnchors432,firstGeneratedSeedSites,he] using hx
    · simp [l,actualFirstOriginalPrKind432,OriginalShortMandatoryKind851.radius]
      positivity
  intro hz
  exact hLive l hquery (by simp [l,hProfile b hm,hz])

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstInnerChosenFinePrLive432
#print axioms Step17Source.Occupied.HardTwo.actualFirstInnerChosenNoisePrLive432
