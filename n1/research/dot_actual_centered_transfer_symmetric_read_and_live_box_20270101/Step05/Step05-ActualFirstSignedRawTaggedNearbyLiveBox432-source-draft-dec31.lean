import Step05ActualFirstIdentityRawTaggedLiveBox432
import Step05ActualFirstSignedTransportedBoxOwnerRadius432
import Step05ActualFirstRawTaggedAllPhysicalIdentity432

/-! Direct actual first nearby local hBox for the true all-signed raw tagged
bank. Apply original local H1 only at physical identity corners,
then transport the original complete Box; signed Q is the literal
same physical outcome, not independently solved. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.NativeSchwartz XuGap.ActualNativeCurvatureChord851 XuGap.ActualAffectedCoarseBoxPrice851
open scoped BigOperators
variable (N M:ℕ+)(cutN:Paper.Lattice N)(cutF:Paper.Lattice(N*2))(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {It Seed:Type}[Fintype It][Nonempty It][DecidableEq It][Fintype Seed]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "NumQ" => actualFirstRawTaggedNoise432 N M step.L step.J cutN T step.hL hNM
  axialDecode member decode δF δQ Cn
local notation "C" => RegisteredFace M.val
local notation "idH" => actualFirstIdentityChannel432
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)(hr:1≤r)
  (A:ActualInnerComponent sites r)(o:originalFullSeedComponent851 sites r)
  (hAo:A∈actualInnerOwnersOfFull sites r o)(h:ActualFirstSignedChannel432)
local notation "ec" => actualOldSignedNativeFaceEquiv432 cutOut h
local notation "AnchorC" => fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1

theorem actualFirstSignedRawTaggedNearbyLiveBox432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config(N*2).val)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(R:ℕ)
    (hδ:0<δQ)(hδ1:δQ<1)(hCn:0≤Cn)
    (hLive:∀l∈generatedLikelihoodRows sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M step.L step.J cutN T step.hL hNM
        axialDecode member decode δF δQ Cn (actualNativeFieldToPaper (N*2) cutF U) a b l≠0)
    (hM:2≤M.val)
    (p K:ℕ)(hp:0<p)(hJ:0<step.J)
    (hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤K*step.L)
    (hodd:2*((step.L-1)/2)=step.L-1)(hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (eP:It≃ActualOldFramePatchIndex432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
    (hMember:∀e d,T.lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d)
    (x:NativeSite M.val)(hx:actualInnerMask sites r A x=true)(z:C×Fin 3)
    (d:ℝ)(hd:dist x (AnchorC z.1)≤d)(hD:d+4≤298*r)
    (hEligIdentity:∀j:Fin 4,let y:=actualOldCoarseBoundaryVertex432 (ec z.1) j;
      ¬rawSiteOK432 (actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM
        axialDecode member decode δF δQ Cn)
        (actualFirstRawMIDConfig432 N cutN (actualNativeFieldToPaper (N*2) cutF U)) y→
      rawSiteEligible432 (actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM
        axialDecode member decode δF δQ Cn)
        (actualFirstRawMIDConfig432 N cutN (actualNativeFieldToPaper (N*2) cutF U)) y (a y)):
    let X:=actualFirstRawTaggedAllChannelInput432 N M step.L step.J cutN cutF cutOut
      T step.hL hNM axialDecode member decode δF δQ Cn hc sc step v
      (actualNativeFieldToPaper (N*2) cutF U) (actualNativeFieldToPaper (N*2) cutF Ubar)
      (actualNativeFieldToPaper M cutOut W) a b hδ1.le R
    let box:=actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h
      (actualFirstRegisteredRawTiledBox432 N M cutF cutN step.L (K+2))
    let bd:=actualFirstSignedIdentityNoiseBox432 M cutOut h actualOldCoarseBoundarySet432
    let k:=actualOldFullBoxCoef432 step.L K Cn δQ
    chord ((X h).coarseGroup z.1)≤fineBoxValue (X h) box k z+noiseBoxValue (X h) bd z:=by
  intro X box bd k
  have h0:=actualFirstRawTaggedAllPhysicalIdentity432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hc sc step v U Ubar W a b hδ1.le R
  have hu:=actualFirstRawTaggedRegisteredIdentityClosure432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hc sc step v U Ubar W a b hδ1.le R
  have hs:=actualFirstRawTaggedAllChannelRegisteredShape432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hc sc step v
    (actualNativeFieldToPaper (N*2) cutF U) (actualNativeFieldToPaper (N*2) cutF Ubar)
    (actualNativeFieldToPaper M cutOut W) a b hδ1.le R
  have hBox0:=actualFirstIdentityRawTaggedLiveBox432 N M cutN cutF T axialDecode member decode δF δQ Cn
    sites r (by linarith) A o hAo hc sc v
      (actualNativeFieldToPaper (N*2) cutF U) (actualNativeFieldToPaper (N*2) cutF Ubar)
      W a b R hδ hδ1 hCn hLive x hx (ec z.1,z.2) hEligIdentity
      hM cutOut p K hp hJ hLarge hSize hodd hcap eP hLift hMember
  simp only [actualNativeFieldToPaper_reindex] at hBox0
  apply actualFirstSignedIdentityBoxTransport432 N M cutF cutN cutOut h (X idH) (X h)
  · intro f
    exact actualFirstRegisteredRawSignedChord432 (N:=N)(M:=M)(cutFine:=cutF)(X:=X) (cutN+1) h hs.1 (hu.2.1 h) f
  · intro q
    exact actualOldRegisteredInputSignedChord432 (X idH) (X h) cutOut h (hs.2.1 idH) (hs.2.1 h) (h0.2.1 h) q
  · intro b0
    have hQ:(X h).Q b0=if h.2 b0.2 then (X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b0)
      else ((X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b0))⁻¹:=by
        rw [h0.2.2 h,actualOldNativeSignedStoredValue432]
    exact actualFirstSignedNoiseChord432 (N:=N)(M:=M)(cutOut:=cutOut)(X:=X) h b0
      hs.2.2 (h0.2.1 h) hQ
  · simpa [h0.1] using hBox0

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedRawTaggedNearbyLiveBox432
