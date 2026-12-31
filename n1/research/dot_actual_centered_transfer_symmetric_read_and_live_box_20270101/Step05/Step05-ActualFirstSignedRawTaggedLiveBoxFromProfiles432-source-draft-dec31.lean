import Step05ActualFirstSignedRawTaggedNearbyLiveBox432
import Step05ActualFirstLocalLiveMIDFrameEligibility432

/-! Direct physical first original local hBox from SAME actual
live selected profile/H1 bank. The corrected H1-or-weak
criterion supplies actual four boundary eligibility receipts.
Transport original identity Box, no signed predictor rerun. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.NativeSchwartz XuGap.ActualNativeCurvatureChord851 XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualChosenSeedSector851
open scoped BigOperators
variable (N M:ℕ+)(cutN:Paper.Lattice N)(cutF:Paper.Lattice(N*2))(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {It:Type}[Fintype It][Nonempty It][DecidableEq It]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM
  axialDecode member decode δF δQ Cn
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "idH" => actualFirstIdentityChannel432
variable (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
  (U Ubar:Config(N*2).val)(W:Config M.val)
  (a:Site M.val→TagA)(b:Link M.val→TagB)(R:ℕ)(hδ:0<δQ)(hδ1:δQ<1)(hCn:0≤Cn)
local notation "Up" => actualNativeFieldToPaper (N*2) cutF U
local notation "X" => actualFirstRawTaggedAllChannelInput432 N M step.L step.J cutN cutF cutOut
  T step.hL hNM axialDecode member decode δF δQ Cn hc sc step v
  Up (actualNativeFieldToPaper (N*2) cutF Ubar) (actualNativeFieldToPaper M cutOut W) a b hδ1.le R
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M step.L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(hr:1≤r)(A:ActualInnerComponent Sites r)
  (o:originalFullSeedComponent851 Sites r)(hAo:A∈actualInnerOwnersOfFull Sites r o)
  (h:ActualFirstSignedChannel432)
local notation "ec" => actualOldSignedNativeFaceEquiv432 cutOut h
local notation "AnchorC" => fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1
variable (regular:Finset (Link(N*2).val))
local notation "Pr" => ActualFirstOriginalPhysicalPr432 N RF RB regular
local notation "kind" => actualFirstOriginalPrKind432 N regular
local notation "anchors" => actualFirstOriginalPrAnchors432 N M step.L (X idH) cutF cutN regular
local notation "queries" => generatedProfileRows Sites r o kind anchors

theorem actualFirstSignedRawTaggedLiveBoxFromProfiles432
    (hLiveH1:∀l∈generatedLikelihoodRows Sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M step.L step.J cutN T step.hL hNM
      axialDecode member decode δF δQ Cn Up a b l≠0)
    (χ:ℝ→ℝ)(δ:ℝ)(hδpos:0<δ)(ht:0<(X idH).t)(hχ:∀q,4≤q→χ q=0)
    (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (hProfile:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hM:2≤M.val)
    (p K:ℕ)(hp:0<p)(hJ:0<step.J)
    (hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤K*step.L)
    (hodd:2*((step.L-1)/2)=step.L-1)(hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (eP:It≃ActualOldFramePatchIndex432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
    (hMember:∀e d,T.lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d)
    (hSmall:96*(p:ℝ)^10*(8*δ*(X idH).t)<δF)
    (hPatch:((K+2:ℕ):ℝ)≤r)
    (x:NativeSite M.val)(hx:actualInnerMask Sites r A x=true)(z:C×Fin 3)
    (d:ℝ)(hd:dist x (AnchorC z.1)≤d)(hD:d+4≤297*r):
    let box:=actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h
      (actualFirstRegisteredRawTiledBox432 N M cutF cutN step.L (K+2))
    let bd:=actualFirstSignedIdentityNoiseBox432 M cutOut h actualOldCoarseBoundarySet432
    let k:=actualOldFullBoxCoef432 step.L K Cn δQ
    chord ((X h).coarseGroup z.1)≤fineBoxValue (X h) box k z+noiseBoxValue (X h) bd z:=by
  have hu:=actualFirstRawTaggedRegisteredIdentityClosure432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hc sc step v U Ubar W a b hδ1.le R
  have hs:=actualFirstRawTaggedAllChannelRegisteredShape432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hc sc step v
    Up (actualNativeFieldToPaper (N*2) cutF Ubar) (actualNativeFieldToPaper M cutOut W)
    a b hδ1.le R
  have hElig:∀j:Fin 4,let y:=actualOldCoarseBoundaryVertex432 (ec z.1) j;
      ¬rawSiteOK432 G (actualFirstRawMIDConfig432 N cutN Up) y→
        rawSiteEligible432 G (actualFirstRawMIDConfig432 N cutN Up) y (a y):=by
    intro j y
    have hy:dist x (toNativeSite y)≤297*r:=by
      have hh:=actualFirstSignedBoxH1CornerRadius432 M cutOut h z.1 j
      linarith [dist_triangle x (AnchorC z.1) (toNativeSite y),
        dist_comm (toNativeSite y) (AnchorC z.1)]
    exact actualFirstLocalLiveMIDFrameEligibility432 N M cutN cutF T axialDecode member decode δF δQ Cn
      X Sf Sn Bad r (by linarith) A o hAo regular Up a b
      (by simpa [actualNativeFieldToPaper_reindex] using hu.1) (hs.1 idH) hLiveH1
      χ δ hδpos ht hχ profile hLive hProfile p K hp (by omega) (by omega) hPatch
      eP hLift hSmall x hx y hy
  exact actualFirstSignedRawTaggedNearbyLiveBox432 N M cutN cutF cutOut T axialDecode member decode δF δQ Cn
    Sites r hr A o hAo h hc sc v U Ubar W a b R hδ hδ1 hCn hLiveH1 hM
    p K hp hJ hLarge hSize hodd hcap eP hLift hMember x hx z d hd (by linarith) hElig

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedRawTaggedLiveBoxFromProfiles432
