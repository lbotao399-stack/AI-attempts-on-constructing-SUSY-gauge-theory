import Step05ActualFirstRegisteredLocalOwnerLiveFinePr432
import ActualOldSignedBoxChosenOwner432
import Step05ActualFirstSignedTypedSeedCountAssembly432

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

theorem actualFirstSignedStrongFineBoxLiveOwner432
    (hF:∀q,(X idH).fx q=q.1∧(X idH).fμ q=orderedFaceAxis q.2 0∧(X idH).fν q=orderedFaceAxis q.2 1)
    (hProfile:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (x:NativeSite M.val)(hx:actualInnerMask Sites r A x=true)
    (q:RF)(hclose:dist x (AnchorF q)≤18*r)
    (hstrong:(X idH).t<chord ((X idH).fineGroup
      (actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h q))):
    actualInnerMask Sites r A (AnchorF q)=true:=by
  classical
  let f:=actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h q
  let l:Pr:=.inl f
  have hi:AnchorF q∈anchors l:=by
    obtain ⟨h0,h1,h2⟩:=hF f
    simpa [l,actualFirstOriginalPrAnchors432,f,h0,h1,h2] using
      actualFirstRawSignedAnchorIncident432 N M L cutN cutF (cutN+1) h q
  have hquery:l∈queries:=by
    unfold generatedProfileRows
    apply actualOldInnerNearbyMandatory432 Sites r A hr o hAo x (AnchorF q) hx kind anchors l
    · exact hi
    · simp [l,actualFirstOriginalPrKind432,OriginalShortMandatoryKind851.radius]
      rw [dist_comm]
      linarith
  have hSf:f∈Sf:=by
    by_contra hf
    have hzero:=actualStrongMandatory χ δ (X idH).t
      (chord ((X idH).fineGroup f)) hδ ht hδt hχ hstrong
    exact hLive l hquery (by simp [l,hProfile f hf,hzero])
  let s:actualChosenSeeds Sf Sn Bad:=⟨.inl f,by simp [actualChosenSeeds,hSf]⟩
  have hs:AnchorF q∈Sites s:=by
    obtain ⟨h0,h1,h2⟩:=hF f
    simpa [s,l,actualFirstOriginalPrAnchors432,firstGeneratedSeedSites,componentFineFace,h0,h1,h2] using hi
  exact actualOldChosenAnchorInnerMask432 Sites r A hr x (AnchorF q) s hx hs hclose

theorem actualFirstSignedStrongNoiseBoxLiveOwner432
    (hB:∀b,(X idH).bond b=b)
    (hProfile:∀b:RB,b∉Sn→profile (.inr (.inl b))=
      (smallProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ))
    (x:NativeSite M.val)(hx:actualInnerMask Sites r A x=true)
    (b:RB)(hclose:dist x (AnchorB b)≤18*r)
    (hstrong:2*W0*(X idH).t<chord ((X idH).noiseGroup
      (actualFirstSignedNoiseNativeEquiv432 M cutOut h b))):
    actualInnerMask Sites r A (AnchorB b)=true:=by
  classical
  let e:=actualFirstSignedNoiseNativeEquiv432 M cutOut h b
  let l:Pr:=.inr (.inl e)
  have hi:AnchorB b∈anchors l:=by
    simpa [l,actualFirstOriginalPrAnchors432,physicalNoiseIncident,hB,e] using
      actualFirstSignedNoiseAnchorIncident432 M cutOut h b
  have hquery:l∈queries:=by
    unfold generatedProfileRows
    apply actualOldInnerNearbyMandatory432 Sites r A hr o hAo x (AnchorB b) hx kind anchors l
    · exact hi
    · simp [l,actualFirstOriginalPrKind432,OriginalShortMandatoryKind851.radius]
      rw [dist_comm]
      linarith
  have hSn:e∈Sn:=by
    by_contra he
    have hn:smallProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup e))≠0:=by
      intro hz
      exact hLive l hquery (by simp [l,hProfile e he,hz])
    have hu:=actualSmallProfileUpper χ (W0*(X idH).t) _ (mul_pos hW ht) hχ hn
    linarith
  let s:actualChosenSeeds Sf Sn Bad:=⟨.inr (.inl e),by simp [actualChosenSeeds,hSn]⟩
  have hs:AnchorB b∈Sites s:=by
    simpa [l,s,actualFirstOriginalPrAnchors432,firstGeneratedSeedSites] using hi
  exact actualOldChosenAnchorInnerMask432 Sites r A hr x (AnchorB b) s hx hs hclose

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedStrongFineBoxLiveOwner432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedStrongNoiseBoxLiveOwner432
