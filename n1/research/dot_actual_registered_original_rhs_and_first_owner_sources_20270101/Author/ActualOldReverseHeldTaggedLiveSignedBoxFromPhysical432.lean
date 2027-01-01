import ActualOldReverseHeldTaggedSignedInputReads432
import ActualOldSignedPhysicalBoxChord432
import ActualOldSignedLiveCoarseBox432
import ActualOldReverseLocalOwnerLivePrerequisites432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualGeneratedOwnerData851 ActualGeneratedComponentIntegrated851
  ActualGeneratedSeedGeometry851 ActualSeedOwnerCardinality851 ActualPhysicalRowPriceBinding851
  ActualSixPhysicalRows851 ActualFiniteSU2OverlapU01 ActualInnerUnionReserve851
  ActualOwnerEnergyBinding851 ActualSelectedEnergyRoster851 ActualCompulsoryOwnerFinal851
  ActualGeneratedOwnerModulus851 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
  ActualGeneratedAffineMask851 ActualOwnerNativeAnchorAffineBind851
  ActualOldReverseRawTaggedPredictor432
  ActualOldReversePhysicalOwnerGeometryValues432 ActualPredictorTrueMean851 NativeSchwartz
open ActualOldReverseOwnerEnergyReentry432 ActualOldReverseSignedAnnularPhysicalDelay432
  ActualOldReverseAnnularPhysicalDelay432 ActualNativeOwnerRawReserve851 ActualAnnularAffineReserve851
  ActualNativeCurvatureChord851
open ActualChosenSeedSector851 ActualInnerOwnerRefinement851 ActualInnerUnionMagnitude851
  ActualOwnerAllFlaggedMagnitude851 ActualLocalOwnerRawSeed851 ActualCompleteFineReserve851
  ActualNativeOwnerSeedCount851 ActualAffectedCoarseBoxPrice851 ActualNativeOwnerFineCount851
  ActualNativeReserveFromCarry851 ActualNativeOwnerSupport851 ActualVeryLargeSeedPrice851 ActualOwnerLossPartition851
open ActualGeneratedOwnerModulus851 ActualAffectedCoarseBoxPrice851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "h0" => actualFirstIdentityChannel432
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (cutC:Paper.Lattice M)
variable (cut:ℕ)(r:ℝ)(tree:Link N.val→Bool)
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "Ref" => actualOldAllChannelCopiedInputTotal432 T steps row v V cutC cut
local notation "Xref" => Ref h0
local notation "sites" => generatedSeedSites Xref step.L (fun x=>x) Sf Sn Bad
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
variable (used:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Rows0" => actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC cut
  sites r tree UF dchart cfrozen χfrozen
local notation "Held" => actualOldOrdinaryNativeHeldChart432 N M step.L V sites r tree
  Rows0 used UF unused y hy cutF
local notation "anchorsTag" => (actualOldReverseLikelihoodAnchors432 (m:=M.val))
variable (covered:Site N.val→Bool)
local notation "Geo" => actualOldReverseHeldTrueOwnerGeometryTotal432 T steps row v cutC cut sites r tree anchorsTag covered
local notation "Frozen" => actualOldReverseFrozenRoster432 sites r step.L tree
local notation "Active" => actualActiveLink sites step.L r tree
local notation "Amat" => fullSelectedGram (Held).w (Held).rows
local notation "Windows0" => actualOldReversePhysicalAllWindows432 (N:=N) step.L r
variable (j0:ℝ)(β:ℂ)(Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
variable (bad:(used→ℝ)→Site N.val→Bool)(rlink:(used→ℝ)→Link N.val→ℝ)
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box0" => (Fin 4→Fin step.L)
local instance : Nonempty Box0:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)
variable (decode:Link M.val→(Fin step.J→Box0)→TagB)
variable (δF δQ Cn:ℝ)(hδ:δQ≤1)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "RawGeo" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
local notation "Moving" => actualOldReverseHeldTaggedMovingInput432 (RawGeo) (Held) a b hδ
  steps step row v V cutC cut
local notation "SiteOK" => (fun (_:Unit)=>rawSiteOK432 (RawGeo))
local notation "Eligible" => (fun (_:Unit)=>rawSiteEligible432 (RawGeo))
local notation "BondOK" => (fun (_:Unit)=>rawBondOK432 (RawGeo))
local notation "Val" => actualOldReverseHeldWeightedOwnerValues432 (Held) (Moving) j0 β Aflat
  step.L r χ rho δ W cchart Sf Sn covered bad Active rlink
  step.J SiteOK Eligible BondOK decode (fun _=>()) a b


variable (z:used→ℝ)(h:H)(inner:ActualInnerComponent sites r)
local notation "X0" => Moving z h0
local notation "X" => Moving z h
local notation "Own" => actualInnerMask sites r inner

/-- One true actual physical raw tag tuple evaluated in Held. The
selected owner factor itself gives physical H1/H300. The actual
identity hBox is transported geometrically to a signed row, including
a transported affected source near an own H2 origin. No transformed
tags or independent signed predictor equality. -/
theorem actualOldReverseHeldTaggedLiveSignedBoxFromPhysical432
    (hr:1≤r)(C0:originalFullSeedComponent851 sites r)(hAC:inner∈actualInnerOwnersOfFull sites r C0)
    (hlive:actualOldReverseSelectedOwnerFactor432 (Geo) (Val) β C0 z≠0)
    (p Kbox:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=(T.sites h0).lift i)
    (hδQ:0<δQ)(hδQ1:δQ<1)(hCn:0≤Cn)(hδpos:0<δ)(hχ:∀u,4≤u→χ u=0)
    (ht:0<v.t)(hM:2≤M.val)(hL2:2≤step.L)
    (hp:0<p)(hJ:0<step.J)(hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤Kbox*step.L)
    (hodd:2*((step.L-1)/2)=step.L-1)(hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (hMember:∀e d,(T.sites h0).lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d)
    (hR:((Kbox+2:ℕ):ℝ)≤r)(hsmall:96*(p:ℝ)^10*(2*δ*v.t)<δF)
    (x:NativeSite M.val)(hx:Own x=true)
    (q:C×Fin 3)(Dnear:ℝ)(hD:Dnear+4≤297*r)
    (hd:dist x (actualOldSignedCoarseAnchor432 cutC h q.1.1)≤Dnear):
    chord (X.coarseGroup q.1)≤
      fineBoxValue X (actualOldRegisteredFineBox432 step.L (Kbox+6))
        (actualOldFullBoxCoef432 step.L Kbox Cn δQ) q+
      noiseBoxValue X actualOldCoarseBoundarySet432 q:=by
  classical
  have hl:=(actualOldReverseSelectedOwnerLivePrerequisites432 (Geo) (Val) C0 β z hlive)
  have hLive:∀l∈generatedProfileRows sites r C0 actualOldOwnerProfileKind432
      (actualOldOwnerProfileAnchors432 X0 step.L covered Active),
      actualOldOwnerProfileValue432 X0 χ rho δ W cchart Sf Sn covered (bad z) Active (rlink z) l≠0:=hl.1
  have hLikLive:∀l∈generatedLikelihoodRows sites r C0 anchorsTag,rawReverseLikelihood432 RawGeo X0.U a b l≠0:=by
    intro l hl'
    simpa [actualOldReverseHeldTaggedMovingInput432,actualOldReverseHeldMovingInput432,registeredOrdinaryInput,
      actualOldOrdinarySignedNativeFieldIdentity432,rawReverseLikelihood432] using hl.2 l hl'
  have hIdU:X0.U=actualOldOrdinarySignedNativeField432 N cutF X0.U h0:=by
    rw [actualOldOrdinarySignedNativeFieldIdentity432]
  have hLikTransport:∀y,rawReverseLikelihood432 RawGeo X0.U a b (toNativeSite y,none)=
      rawReverseLikelihood432 RawGeo X0.U a b (actualOldSignedCoarseAnchor432 cutC h0 y,none):=by
    intro y
    simp [actualOldSignedCoarseAnchor432,actualOldSignedNativeOrientedStartIdentity432]
  have hQ0:X0.Q=rawPredictor432 RawGeo X0.U a b hδQ1.le:=by
    simp [actualOldReverseHeldTaggedMovingInput432,actualOldReverseHeldMovingInput432,
      actualOldReverseHeldRawQ432,registeredOrdinaryInput,actualOldOrdinarySignedNativeFieldIdentity432]
  let f:C:=actualOldSignedNativeFace432 cutC h q.1
  have hf:dist x (actualOldSignedCoarseAnchor432 cutC h0 f.1)≤Dnear+2:=by
    have hcorner:=actualOldSignedFaceLowerDistance432 cutC h q.1
    have hcorner':dist (actualOldSignedCoarseAnchor432 cutC h q.1.1)
      (actualOldSignedCoarseAnchor432 cutC h0 f.1)≤2:=by
      simp only [actualOldSignedCoarseAnchor432,actualOldSignedNativeOrientedStartIdentity432,f]
      exact_mod_cast hcorner
    linarith [dist_triangle x (actualOldSignedCoarseAnchor432 cutC h q.1.1)
      (actualOldSignedCoarseAnchor432 cutC h0 f.1)]
  have hPhysical:=actualOldSignedLiveCoarseBox432 T axialDecode member decode δF δQ Cn
    X0 X0 cutC h0 (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩) hIdU
    Sf Sn Bad r inner C0 (by linarith) hAC covered Active χ rho δ W cchart (bad z) (rlink z)
    hLive ht hδpos hχ p Kbox eP hLift a b a b hLikTransport hLikLive
    hδQ hδQ1 hCn hQ0 (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>rfl) hM
    hp hJ hLarge hSize hodd hcap hMember hR hsmall x hx (f,q.2) (Dnear+2) (by linarith) hf
  obtain ⟨hU,hV,hQ⟩:=actualOldReverseHeldTaggedSignedInputReads432 RawGeo Held a b hδ
    steps step row v V cutC cut z h
  have hk:0≤actualOldFullBoxCoef432 step.L Kbox Cn δQ:=by
    unfold actualOldFullBoxCoef432 actualOldFrameBoxConstant432
    positivity
  have hh:=actualOldSignedPhysicalBoxChord432 X0 X cutF cutC h
    (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩)
    (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩)
    (fun _=>rfl) (fun _=>rfl) hU hV hQ step.L (Kbox+2) step.hL hL2 hNM hodd
    (actualOldFullBoxCoef432 step.L Kbox Cn δQ) hk q hPhysical
  exact hh
end
end Step17Source.Occupied.Marked
