import Step05ActualFirstIdentityRawTiledBoxPhysical432
import Step05ActualFirstLocalLiveH1MIDBox432
import Step05ActualFirstRawTaggedAllPhysicalIdentity432

/-! Direct original first identity physical local Box on a live
selected owner, true raw MID predictor and no old numerical input.
Only actual four boundary site fallback eligibilities are needed; these are supplied by the exact local H1-or-weak split, not H1 alone. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.NativeSchwartz XuGap.ActualNativeCurvatureChord851 XuGap.ActualAffectedCoarseBoxPrice851
open scoped BigOperators
variable (N M:ℕ+)(cutN:Paper.Lattice N)(cutF:Paper.Lattice(N*2))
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
local notation "G" => actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM
  axialDecode member decode δF δQ Cn
local notation "C" => RegisteredFace M.val
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)(hr:0≤r)
  (A:ActualInnerComponent sites r)(o:originalFullSeedComponent851 sites r)
  (hAo:A∈actualInnerOwnersOfFull sites r o)

theorem actualFirstIdentityRawTaggedLiveBox432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Paper.GaugeField(N*2))(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(R:ℕ)
    (hδ:0<δQ)(hδ1:δQ<1)(hCn:0≤Cn)
    (hLive:∀l∈generatedLikelihoodRows sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M step.L step.J cutN T step.hL hNM
        axialDecode member decode δF δQ Cn U a b l≠0)
    (x:NativeSite M.val)(hx:actualInnerMask sites r A x=true)
    (z:C×Fin 3)
    (hElig:∀k:Fin 4,let y:=actualOldCoarseBoundaryVertex432 z.1 k;
      ¬rawSiteOK432 G (actualFirstRawMIDConfig432 N cutN U) y→
        rawSiteEligible432 G (actualFirstRawMIDConfig432 N cutN U) y (a y))
    (hM:2≤M.val)(cutOut:Paper.Lattice M)
    (p K:ℕ)(hp:0<p)(hJ:0<step.J)
    (hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤K*step.L)
    (hodd:2*((step.L-1)/2)=step.L-1)(hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (eP:It≃ActualOldFramePatchIndex432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
    (hMember:∀e d,T.lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d):
    let Q:=NumQ U a b hδ1.le
    let X:=registeredFirstInput N M hc sc step v cutF cutN
      (sourceConfig (N*2) cutF U) (sourceConfig (N*2) cutF Ubar) W Q R
    let k:=actualOldFullBoxCoef432 step.L K Cn δQ
    chord (X.coarseGroup z.1)≤
      fineBoxValue X (actualFirstRegisteredRawTiledBox432 N M cutF cutN step.L (K+2)) k z+
      noiseBoxValue X actualOldCoarseBoundarySet432 z:=by
  intro Q X k
  have hk:0≤k:=by unfold k actualOldFullBoxCoef432 actualOldFrameBoxConstant432;positivity
  apply actualFirstIdentityRawTiledBoxTransfer432 N M cutF cutN hc sc step v U Ubar W Q R
    (K+2) k hk z
  let Y:=actualFirstMIDRegisteredBoxInput432 N M cutN hc sc step v U Ubar W Q R
  exact actualFirstMIDRawTaggedLocalBoxPhysical432 T axialDecode member decode δF δQ Cn
    Y a b hδ hδ1 hCn rfl z hElig (fun _=>⟨rfl,rfl,rfl⟩)
      (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>rfl) hM cutOut p K hp hJ hLarge hSize hodd hcap eP hLift hMember

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstIdentityRawTaggedLiveBox432
