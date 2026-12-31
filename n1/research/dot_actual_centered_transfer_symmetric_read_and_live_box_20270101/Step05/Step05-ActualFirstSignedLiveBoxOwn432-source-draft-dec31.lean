import Step05ActualFirstSignedTransportedBoxOwnerRadius432
import Step05ActualFirstRawTaggedAllPhysicalIdentity432

/-! Actual first transported physical Box hOwnF/hOwnB on one
original live inner owner, for the exact actual signed row masks.
Uses actual physical radius and original live typed fine/noise
profile; no arbitrary outside-owner numerical condition. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
(hNM:N.val=L*M.val)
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
local notation "AnchorC" => fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1
local notation "ef" => actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h
local notation "eb" => actualFirstSignedNoiseNativeEquiv432 M cutOut h
variable (regular:Finset(Link (N*2).val))
local notation "Pr" => ActualFirstOriginalPhysicalPr432 N RF RB regular
local notation "kind" => actualFirstOriginalPrKind432 N regular
local notation "anchors" => actualFirstOriginalPrAnchors432 N M L (X idH) cutF cutN regular
local notation "queries" => generatedProfileRows Sites r o kind anchors

theorem actualFirstSignedLiveBoxOwn432(K0:ℕ)(hK:(K0:ℝ)+4≤18*r)
    (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (χ:ℝ→ℝ)(δ W0:ℝ)(hδ:0<δ)(hδt:2*δ≤1)(hW:0<W0)
    (ht:0<(X idH).t)(hχ:∀z,4≤z→χ z=0)
    (hF:∀h q,(X h).fx q=q.1∧(X h).fμ q=orderedFaceAxis q.2 0∧(X h).fν q=orderedFaceAxis q.2 1)
    (hB:∀h b,(X h).bond b=b)
    (hU:(X h).U=actualFirstRawSignedNativeField432 N cutF (cutN+1) h (X idH).U)
    (hV:(X h).V=actualOldOrdinarySignedNativeField432 M cutOut (X idH).V h)
    (hQ:∀b,(X h).Q b=if h.2 b.2 then (X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b)
      else ((X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b))⁻¹)
    (hts:(X h).t=(X idH).t)
    (hProfileF:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hProfileB:∀b:RB,b∉Sn→profile (.inr (.inl b))=
      (smallProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ)):
    let box:=actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h
      (actualFirstRegisteredRawTiledBox432 N M cutF cutN L K0)
    let bd:=actualFirstSignedIdentityNoiseBox432 M cutOut h actualOldCoarseBoundarySet432
    (∀q:C,actualInnerMask Sites r A (AnchorC q)=true→∀p∈box q,
      (X h).t<chord ((X h).fineGroup p)→actualInnerMask Sites r A (AnchorF p)=true)∧
    (∀q:C,actualInnerMask Sites r A (AnchorC q)=true→∀b∈bd q,
      2*W0*(X h).t<chord ((X h).noiseGroup b)→actualInnerMask Sites r A (AnchorB b)=true):=by
  intro box bd
  constructor
  · intro q hq p hp hstrong
    have hdist:=actualFirstSignedTransportedRawBoxOwnerRadius432 N M L cutF cutN cutOut hNM h K0 q p hp
    have hdist':dist (AnchorC q) (AnchorF p)≤18*r:=by
      rw [dist_comm];exact hdist.trans hK
    have hs:(X idH).t<chord ((X idH).fineGroup (ef p)):=by
      simpa [hts,actualFirstRegisteredRawSignedChord432 N M L cutN cutF X (cutN+1) h hF hU] using hstrong
    exact actualFirstSignedStrongFineBoxLiveOwner432 N M L cutF cutN X Sf Sn Bad r hr A o hAo h
      regular profile hLive χ δ hδ hδt ht hχ (hF idH) hProfileF (AnchorC q) hq p hdist' hs
  · intro q hq b hb hstrong
    have hdist:=actualFirstSignedTransportedNoiseBoxOwnerRadius432 M cutOut h q b hb
    have hdist':dist (AnchorC q) (AnchorB b)≤18*r:=by
      rw [dist_comm]
      exact hdist.trans (by linarith)
    have hs:2*W0*(X idH).t<chord ((X idH).noiseGroup (eb b)):=by
      simpa [hts,eb,actualFirstSignedNoiseChord432 N M L cutF cutN cutOut X h b hB hV (hQ b)] using hstrong
    exact actualFirstSignedStrongNoiseBoxLiveOwner432 N M L cutF cutN cutOut X Sf Sn Bad r hr A o hAo h
      regular profile hLive χ W0 hW ht hχ (hB idH) hProfileB (AnchorC q) hq b hdist' hs

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedLiveBoxOwn432
