import ActualFirstLocalPrimitiveOwner432
import OriginalActualOwnerNativeAnchorAffineBind851

/-! Source candidate binding the actual live-Pr count to the exact
physical local primitive reserve. The same actual flags, masks,
signed raw Input and thresholds are retained. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
  XuGap.ActualAnchoredInnerChosenCount851 XuGap.ActualLocalOwnerRawSeed851 XuGap.ActualOwnerEnergyBinding851
open XuGap.ActualFirstLocalPrimitiveOwner432 XuGap.ActualNativeOwnerRawReserve851
  XuGap.ActualOwnerAllFlaggedMagnitude851 XuGap.ActualOwnerNativeAnchorAffineBind851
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



theorem actualFirstInnerLivePrPrimitiveReserve432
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
      (largeProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ))
    (c μ:ℝ)
    (p:LocalPrimitives (X h)
      (rawOwned (actualInnerMask Sites r A) AnchorF)
      (rawOwned (actualInnerMask Sites r A) AnchorB)
      (rawOwned (actualInnerMask Sites r A) (fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1))
      (rawOwned (actualInnerMask Sites r A) (actualFirstSignedComplementAnchor432 N M L cutN cutOut h))
      (actualFirstInnerFlagSites432 N M L cutF cutN X Sf Sn Bad r A) c μ)
    (hδp:p.δf=δ)(hWp:p.W=W0):
    c/8*(X h).t^2*((actualInnerSeeds Sites r A).card:ℝ)+
      μ/8*(X h).t*flaggedMagnitude (X h)
        (rawOwned (actualInnerMask Sites r A) (fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1)) ≤
    rawOwnedEnergy (actualInnerMask Sites r A) AnchorF AnchorB
      (fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1)
      (actualFirstSignedComplementAnchor432 N M L cutN cutOut h) (X h).eval := by
  have hCount:=actualFirstInnerLivePrCountExact432 N M L cutF cutN cutOut X Sf Sn Bad
    r hr A o hAo h regular profile hLive χ δ W0 hδ hW ht
    hFShape hBShape hU hV hQ hts hplateau hProfileF hProfileB
  rw [←hδp,←hWp] at hCount
  rw [actualRawOwnedNative]
  exact p.chosenLower (X h) _ hCount

end Step17Source.Occupied.HardTwo
