import Step05ActualFirstRegisteredLocalOwnerLiveFinePr432
import ActualOldSignedBoxChosenOwner432
import Step05ActualFirstSignedPayloadFlagsExact432
import Step05ActualFirstInnerChosenLivePrPayload432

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
  XuGap.ActualAnchoredInnerChosenCount851 XuGap.ActualLocalOwnerRawSeed851 XuGap.ActualOwnerEnergyBinding851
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



theorem actualFirstInnerLivePrCountExact432
    (hFShape:∀h q,(X h).fx q=q.1 ∧ (X h).fμ q=orderedFaceAxis q.2 0 ∧ (X h).fν q=orderedFaceAxis q.2 1)
    (hBShape:∀h b,(X h).bond b=b)
    (hU:(X h).U=actualFirstRawSignedNativeField432 N cutF (cutN+1) h (X idH).U)
    (hV:(X h).V=actualOldOrdinarySignedNativeField432 M cutOut (X idH).V h)
    (hQ:∀b,(X h).Q b=if h.2 b.2 then (X idH).Q
      (actualOldOrdinarySignedNativeStored432 cutOut h b)
      else ((X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b))⁻¹)
    (hts:(X h).t=(X idH).t)
    (hplateau:∀z,0≤z→z≤1→χ z=1)
    (hProfileF:∀f:RF,f∈Sf→profile (.inl f)=
      (largeProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hProfileB:∀b:RB,b∈Sn→profile (.inr (.inl b))=
      (largeProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ)):
    (actualInnerSeeds Sites r A).card≤actualN (X h)
      (rawOwned (actualInnerMask Sites r A) AnchorF)
      (rawOwned (actualInnerMask Sites r A) AnchorB)
      (actualFirstInnerFlagSites432 N M L cutF cutN X Sf Sn Bad r A) δ W0:=by
  classical
  let ef:Equiv.Perm RF:=(actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h).symm
  let eb:Equiv.Perm RB:=(actualFirstSignedNoiseNativeEquiv432 M cutOut h).symm
  have hf:∀f:RF,.inl f∈payload Sf Sn Bad Sites r A→
      largeProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f))≠0:=by
    intro f hf
    exact actualFirstInnerChosenFinePrLive432 N M L cutF cutN X Sf Sn Bad r hr A o hAo
      regular profile hLive χ δ hProfileF f hf
  have hb:∀b:RB,.inr (.inl b)∈payload Sf Sn Bad Sites r A→
      largeProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b))≠0:=by
    intro b hb
    exact actualFirstInnerChosenNoisePrLive432 N M L cutF cutN X Sf Sn Bad r hr A o hAo
      regular profile hLive χ W0 hProfileB b hb
  have hc:=actualFirstSignedTypedSeedCountLocalPayload432 N M L cutF cutN cutOut X Sf Sn Bad
    (cutN+1) h hFShape hBShape hU hV hQ hts r hr A δ W0 hδ hW ht χ hplateau hf hb
  change (actualInnerSeeds Sites r A).card≤actualN (X h)
      (rawOwned (actualInnerMask Sites r A) AnchorF)
      (rawOwned (actualInnerMask Sites r A) AnchorB)
      (actualPhysicalChannelPayload432 Sf Sn Bad Sites r A ef eb).toRight.toRight δ W0 at hc
  rw [actualFirstSignedPayloadFlagsExact432 N M L cutF cutN X Sf Sn Bad r A hr ef eb] at hc
  exact hc

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstInnerLivePrCountExact432
