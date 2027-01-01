import ActualOldReverseHeldTaggedLocalMagnitudeTotalLiveDistinct432
import ActualOldReverseHeldTaggedLiveSignedBoxFromPhysical432
import ActualOldRegisteredSignedFineClosures432
import ActualOldRegisteredBoxColumnPrice432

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
variable (Daff Kbox:ℕ)(Tlarge:ℝ)
local notation "Rbox" => Kbox+6
local notation "k" => actualOldFullBoxCoef432 step.L Kbox Cn δQ
local notation "Lfr" => k*(6*(step.L:ℝ)^4*(2*(Rbox:ℝ)+1)^4)
local notation "Lfc" => 3*k*(256*(1+(Rbox:ℝ))^4)
local notation "Lnr" => (4:ℝ)
local notation "Lnc" => 3*(256*(1+(1:ℝ))^4)
local notation "X" => Moving z h
local notation "Own" => actualInnerMask sites r inner
local notation "Af" => rawOwned Own ((Geo).fine h)
local notation "Ab" => rawOwned Own ((Geo).noise h)
local notation "Ac" => rawOwned Own ((Geo).coarse h)
local notation "Ak" => rawOwned Own ((Geo).compl h)
local notation "G" => actualOldInnerFlagSites432 Xref step.L Sf Sn Bad r inner
local notation "Aff" => actualOldSignedAffectedFace432 X step.L cutF cutC h Ac Daff Tlarge
local notation "box" => actualOldRegisteredFineBox432 step.L Rbox
local notation "bd" => actualOldCoarseBoundarySet432
local notation "med" => actualOldFlagMedWitness432 cutC h
local notation "fine" => actualOldFlagFineWitness432 step.L cutF h Rbox
local notation "noise" => actualOldFlagNoiseWitness432 cutC h
local notation "Kinc" => (2*(Rbox+6)+1)^4

/-! The actual original live required B factor itself supplies every
owned H300 profile read and the actual signed current Moving source
itself supplies U,V,Q covariance, without a separate profile or
signed-field receipt. Original physical numerical bounds unchanged. -/
theorem actualOldReverseHeldTaggedLocalMagnitudeTotalPhysical432
    (hr:1≤r)(hBad:Bad=actualOutputBadSites Xref)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hδpos:0<δ)(hχ:∀u,0≤u→u≤1→χ u=1)
    (C0:originalFullSeedComponent851 sites r)(hAC:inner∈actualInnerOwnersOfFull sites r C0)
    (hlive:actualOldReverseSelectedOwnerFactor432 (Geo) (Val) β C0 z≠0)
    (δc Lcap Bfine Bnoise Cpath Cf CnoiseLoss Ca CarryCap E Bdef c:ℝ)
    (hcd:0≤X.cd)(hκ:0≤X.κ)(hcdc:0≤X.cdc)(hbf:0≤X.bf)(ht:0<X.t)(hs:0<X.rsel)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hL:0≤Lcap)(hBf:0≤Bfine)(hBn:0≤Bnoise)(hC:0≤Cpath)(hδc:δc≤1)(hbc:X.bc≤X.cdc/8)
    (hδf:0≤δ)(hW:0<W)(hc:0≤c)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hMf:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤Bfine)
    (hMn:∀ b:B,∀ a:Fin 3,∑ q:CC C,|X.M (.inr (b,a)) q|≤Bnoise)
    (hpreQuad:24*Bfine*carryCap X Lcap≤Real.sqrt X.cd*δ)
    (hpreLinear:12*Bfine*carryCap X Lcap*Real.sqrt X.cd≤X.bf)
    (hpreOmit:24*Bfine*carryCap X Lcap*Cpath*(nativeCountCap X+1)≤X.bf)
    (hpreNoise:24*Bnoise*carryCap X Lcap≤Real.sqrt X.κ*W)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath)
    (hd:∀ p q:F,X.df p q=faceDist (fineAnchor X) p q)
    (hδt:2*δ≤1)(hχ0:∀u,4≤u→χ u=0)
    (hlog:∀q∈S X,v.rsel*Real.log (chord (X.fineGroup q)/v.t)≤(cut:ℝ))
    (hRad:((cut/step.L+1:ℕ):ℝ)≤18*r)
    (p:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=(T.sites h0).lift i)
    (hδQ:0<δQ)(hδQ1:δQ<1)(hCnGeo:0≤Cn)
    (hM:2≤M.val)(hL2:2≤step.L)(hp:0<p)(hJ:0<step.J)
    (hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤Kbox*step.L)
    (hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (hMember:∀e d,(T.sites h0).lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d)
    (hR:((Kbox+2:ℕ):ℝ)≤r)(hRbox:((Rbox:ℕ):ℝ)≤18*r)
    (hWeak:96*(p:ℝ)^10*(2*δ*v.t)<δF)
    (hT:0<Tlarge)(htT:X.t≤Tlarge)(hWT:W*X.t≤Tlarge)(hVeryNoise:2*W*X.t≤Tlarge)
    (hCountW:c*(Kinc+1:ℝ)≤X.cd*δ^2/4)(hCountF:c*(Kinc+1:ℝ)≤X.bf/4)(hCountB:c*(Kinc+1:ℝ)≤X.κ*W^2/4)
    (hCountC:c*(Kinc+1:ℝ)*X.t^2≤X.cdc/4*X.tc^2)
    (hV:0≤CarryCap)(hCarry:∀ q:CC C,|carry X.eval q|≤CarryCap)
    (hSmall:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,
      |(X.eval.Mᵀ *ᵥ eAll X.eval) (q,i,a)-X.eval.coarse (q,i,a)|≤E)
    (hDef:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤Bdef)
    (hNoLarge:∀ q∈Ac\Aff,chord (X.coarseGroup q)≤δc)
    (hCf:0≤Cf)(hCn:0≤CnoiseLoss)(hCa:0≤Ca)(hFine:Cf≤X.bf/16)(hNoise:CnoiseLoss/(2*W)≤X.κ/16)
    (hLargeFine:Ca*X.t≤(X.bf/16)*Tlarge)(hLargeNoise:Ca*X.t^2≤(X.κ/16)*Tlarge^2)
    (hNumericalAffected:(∑ q∈Aff,(coarseLoss X δc q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|))≤
      Cf*fineLinear X Af+CnoiseLoss*X.t*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))+
      Ca*X.t^2*((veryFine X Af Tlarge).card:ℝ)+Ca*X.t^2*((veryNoise X Ab Tlarge).card:ℝ))
    (hDelayedUnaffected:(X.cdc*X.tc^4/8+6*CarryCap*E+3*CarryCap^2*Bdef)*((Ac\Aff).card:ℝ)≤
      c/4*X.t^2*(actualN X Af Ab G δ W:ℝ))
    -- Literal direct (10.5) Box geometry and native column prices on the
    -- SAME physical owner, now retaining the sum of all flagged faces.
    (μ:ℝ)(hμ:0≤μ)
    (hBoxSmall:X.t*Lfr+(2*W*X.t)*Lnr≤δc/2)
    (hMedium:μ*X.t≤X.cdc*X.tc/4)(hFineMag:μ*(2*Lfc)≤X.bf/4)
    (hNoiseMag:μ*(Lnc/W)≤X.κ/4)
    (hFlagSmall:Tlarge*(k*(6*(step.L:ℝ)^4*(2*(Rbox:ℝ)+1)^4)+4)≤δc):
    c/8*v.t^2*((actualInnerSeeds sites r inner).card:ℝ)+
      μ/8*v.t*ownedFlaggedMagnitude X Own ((Geo).coarse h)≤
      rawOwnedEnergy Own ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h) :=by
  classical
  let X0:=Moving z h0
  obtain ⟨hSignedU,hSignedV,hSignedQ⟩:=actualOldReverseHeldTaggedSignedInputReads432 (RawGeo)
    (Held) a b hδ steps step row v V cutC cut z h
  have hLive:∀l∈generatedProfileRows sites r C0 actualOldOwnerProfileKind432
      (actualOldOwnerProfileAnchors432 X0 step.L covered Active),
      actualOldOwnerProfileValue432 X0 χ rho δ W cchart Sf Sn covered (bad z) Active (rlink z) l≠0:=
    (actualOldReverseSelectedOwnerLivePrerequisites432 (Geo) (Val) C0 β z hlive).1
  have hClosures:=actualOldRegisteredSignedFineClosures432 (actualOldDiagonalHistory432 steps) step row v
    ((Held).rawNative z) (Held).Ubar V (actualOldReverseHeldRawQ432 RawGeo Held a b hδ z) cut
    cutF cutC h Sf Sn Bad r inner C0 (by linarith) hAC covered Active χ rho δ W cchart (bad z) (rlink z)
    (by simpa [X0,actualOldReverseHeldTaggedMovingInput432,actualOldReverseHeldMovingInput432,
      actualOldOrdinarySignedNativeFieldIdentity432,registeredOrdinaryInput] using hLive)
    ht hδpos hδt hW hχ0 hNM hodd hs hlog hRad
  have hOwner:=hClosures.1
  have hClosure:=hClosures.2
  have hOwns:=actualOldSignedDirectBoxOwners432 X0 X cutF cutC h
    (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>rfl) (fun _=>rfl)
    step.L Sf Sn Bad r inner C0 (by linarith) hAC covered Active χ rho δ W cchart (bad z) (rlink z)
    hLive ht hδpos hδt hW hχ0 rfl hSignedU hSignedV hSignedQ Rbox step.hL hNM hodd hRbox (by linarith)
  have hk:0≤k:=by unfold actualOldFullBoxCoef432 actualOldFrameBoxConstant432; positivity
  have hFr:∀q:C×Fin 3,∑ p:F,|fineBoxCoef box k p q|≤Lfr:=
    actualOldRegisteredFineBoxRow432 step.L Rbox step.hL hNM k hk
  have hFc:∀p∈Af,X.t<chord (X.fineGroup p)→∑q:C×Fin 3,|fineBoxCoef box k p q|≤Lfc:=
    fun p _ _=>actualOldRegisteredBoxFineColumn432 X (fun _=>rfl) (fun _=>⟨rfl,rfl,rfl⟩) step.L Rbox k hk p
  have hNr:∀q:C×Fin 3,∑b:B,|noiseBoxCoef bd b q|≤Lnr:=actualOldRegisteredBoxNoiseRow432
  have hNc:∀b∈Ab,2*W*X.t<chord (X.noiseGroup b)→∑q:C×Fin 3,|noiseBoxCoef bd b q|≤Lnc:=
    fun b _ _=>actualOldRegisteredBoxNoiseColumn432 X (fun _=>rfl) (fun _=>⟨rfl,rfl,rfl⟩) b
  have hBox:∀q:C×Fin 3,q.1∈Ac→chord (X.coarseGroup q.1)≤fineBoxValue X box k q+noiseBoxValue X bd q:=by
    intro q hq
    let x:=actualOldSignedCoarseAnchor432 cutC h q.1.1
    have hx:Own x=true:=(Finset.mem_filter.mp hq).2
    exact actualOldReverseHeldTaggedLiveSignedBoxFromPhysical432 T steps row v cutC cut r tree Sf Sn Bad
      UF dchart cfrozen χfrozen used unused y hy covered j0 β Aflat χ rho δ W cchart bad rlink
      axialDecode member decode δF δQ Cn hδ a b z h inner hr C0 hAC hlive
      p Kbox eP hLift hδQ hδQ1 hCnGeo hδpos hχ0 ht hM hL2 hp hJ hLarge hSize hodd hcap hMember hR hWeak
      x hx q 0 (by linarith) (by simp [x])
  exact actualOldReverseHeldTaggedLocalMagnitudeTotalLiveDistinct432 T steps row v cutC cut r tree Sf Sn Bad
    UF dchart cfrozen χfrozen used unused y hy anchorsTag covered j0 β Aflat χ rho δ W cchart bad rlink
    axialDecode member decode δF δQ Cn hδ a b z h inner Daff Rbox Tlarge
    hr hBad hodd hδpos hχ C0 hAC hlive
    δc Lcap Bfine Bnoise Cpath Cf CnoiseLoss Ca CarryCap E Bdef c
    hcd hκ hcdc hbf ht hs hTc hfit hL hBf hBn hC hδc hbc hδf hW hc
    hell hMf hMn hpreQuad hpreLinear hpreOmit hpreNoise hrow hcol hd hOwner hClosure
    hT htT hWT hVeryNoise hCountW hCountF hCountB hCountC hV hCarry
    hSmall hDef hNoLarge hCf hCn hCa hFine hNoise hLargeFine hLargeNoise hNumericalAffected
    hDelayedUnaffected k μ Lfr Lfc Lnr Lnc hk hμ (by positivity) (by positivity) (by positivity) (by positivity)
    hBox hFr hFc hNr hNc hOwns.1 hOwns.2 hBoxSmall hMedium hFineMag hNoiseMag hFlagSmall
end
end Step17Source.Occupied.Marked
