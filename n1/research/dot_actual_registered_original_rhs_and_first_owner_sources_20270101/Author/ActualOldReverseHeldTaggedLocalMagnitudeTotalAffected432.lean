import ActualOldReverseHeldTaggedAffectedPriceTotalPhysical432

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
open ActualAffectedNativeFineSource851 ActualAffectedNativeFineBound851
  ActualAffectedNativeNoiseBound851 ActualAffectedNativeCoarseSource851
local notation "Dcut" => ((cut/step.L:ℕ):ℝ)
local notation "CountCap" => 6*(2*(Daff:ℝ)+1)^4
variable (MfRecv MfSend MnRecv MnSend Nrow Ncol Cpath Ecrow Eccol Lcap:ℝ)
local notation "CarryFactor" => 2*carryCap X Lcap
local notation "CarryCap" => CarryFactor*X.t
local notation "RoughDef" => 1+(MfRecv*MfSend+MnRecv*MnSend)+Ncol*Nrow
local notation "Bf" => 6*MfRecv*max (Real.sqrt X.cd) Cpath
local notation "Bn" => 12*W*MnRecv*Real.sqrt X.κ
local notation "Bc" => 6*max (Real.sqrt X.cdc) Ecrow*(Lfr+8*W)
local notation "Bbox" => Lfr+8*W
local notation "Ff" => 3*MfSend*(Real.sqrt X.cd+Cpath)
local notation "Fc" => (Real.sqrt X.cdc+Eccol)*Lfc
local notation "Nn" => 3*MnSend*Real.sqrt X.κ
local notation "Nc" => (Real.sqrt X.cdc+Eccol)*Lnc
local notation "Cf" => CarryFactor*(Ff+Fc)+2*X.bc*Lfc
local notation "CnoiseLoss" => CarryFactor*(Nn+Nc)+2*X.bc*Lnc
local notation "Ca" => (X.cdc+3*CarryFactor^2*RoughDef+CarryFactor*(Bf+Bn+Bc)+2*X.bc*Bbox)*CountCap

/-- Direct actual local count+magnitude, now also constructing the
same affected price from the original before-L row/column rates and
actual owner/Box closure/physical cut. Only actual unaffected
Taylor and its coupling delay remain the quantitative row receipts. -/
theorem actualOldReverseHeldTaggedLocalMagnitudeTotalAffected432
    (hr:1≤r)(hBad:Bad=actualOutputBadSites Xref)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hδpos:0<δ)(hχ:∀u,0≤u→u≤1→χ u=1)
    (C0:originalFullSeedComponent851 sites r)(hAC:inner∈actualInnerOwnersOfFull sites r C0)
    (hlive:actualOldReverseSelectedOwnerFactor432 (Geo) (Val) β C0 z≠0)
    (δc E Bdef c:ℝ)
    (hcd:0≤X.cd)(hκ:0≤X.κ)(hcdc:0≤X.cdc)(hbf:0≤X.bf)(ht:0<X.t)(hs:0<X.rsel)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hL:0≤Lcap)(hMfSend:0≤MfSend)(hMnSend:0≤MnSend)(hC:0≤Cpath)
    (hMfRecv:0≤MfRecv)(hMnRecv:0≤MnRecv)(hNrow:0≤Nrow)(hNcol:0≤Ncol)(hEcrow:0≤Ecrow)(hEccol:0≤Eccol)
    (hbc0:0≤X.bc)(hsmallTc:X.tc≤Real.sqrt 2)
    (hMFr:∀q:CC C,∑p:FC F,|X.M (.inl p) q|≤MfRecv)
    (hMNr:∀q:CC C,∑p:BC B,|X.M (.inr p) q|≤MnRecv)
    (hNr:∀p:K,∑q:CC C,|X.N p q|≤Nrow)
    (hNc:∀q:CC C,∑p:K,|X.N p q|≤Ncol)
    (hECr:∀p:C,∀a:Fin 3,∑z:C×Fin 3,|X.ellc (p,a) z|≤Ecrow)
    (hECc:∀z:C×Fin 3,∑p:C×Fin 3,|X.ellc p z|≤Eccol)(hδc:δc≤1)(hbc:X.bc≤X.cdc/8)
    (hδf:0≤δ)(hW:0<W)(hc:0≤c)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hMf:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤MfSend)
    (hMn:∀ b:B,∀ a:Fin 3,∑ q:CC C,|X.M (.inr (b,a)) q|≤MnSend)
    (hpreQuad:24*MfSend*carryCap X Lcap≤Real.sqrt X.cd*δ)
    (hpreLinear:12*MfSend*carryCap X Lcap*Real.sqrt X.cd≤X.bf)
    (hpreOmit:24*MfSend*carryCap X Lcap*Cpath*(nativeCountCap X+1)≤X.bf)
    (hpreNoise:24*MnSend*carryCap X Lcap≤Real.sqrt X.κ*W)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath)
    (hd:∀ p q:F,X.df p q=faceDist (fineAnchor X) p q)
    (hδt:2*δ≤1)(hχ0:∀u,4≤u→χ u=0)
    (hlog:∀q∈S X,v.rsel*Real.log (chord (X.fineGroup q)/v.t)≤(cut:ℝ))
    (hRad:((cut/step.L+1:ℕ):ℝ)≤18*r)
    (hRowner:Dcut+(Rbox:ℝ)≤18*r)(hBowner:Dcut+2≤18*r)(hRfine:2*((cut/step.L+1:ℕ):ℝ)≤18*r)
    (hDaff:(Daff:ℝ)≤18*r)(hDframe:Dcut+4≤297*r)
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
    (hSmall:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,
      |(X.eval.Mᵀ *ᵥ eAll X.eval) (q,i,a)-X.eval.coarse (q,i,a)|≤E)
    (hDef:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤Bdef)
    (hNoLarge:∀ q∈Ac\Aff,chord (X.coarseGroup q)≤δc)
    (hFine:Cf≤X.bf/16)(hNoise:CnoiseLoss/(2*W)≤X.κ/16)
    (hLargeFine:Ca*X.t≤(X.bf/16)*Tlarge)(hLargeNoise:Ca*X.t^2≤(X.κ/16)*Tlarge^2)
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
      rawOwnedEnergy Own ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h)  :=by
  classical
  have hMFc:∀p:FC F,∑q:CC C,|X.M (.inl p) q|≤MfSend:=fun p=>hMf p.1 p.2.1 p.2.2
  have hMNc:∀p:BC B,∑q:CC C,|X.M (.inr p) q|≤MnSend:=fun p=>hMn p.1 p.2
  obtain ⟨hCarry,hNumericalAffected⟩:=actualOldReverseHeldTaggedAffectedPriceTotalPhysical432 T steps row v cutC cut
    r tree Sf Sn Bad UF dchart cfrozen χfrozen used unused y hy covered j0 β Aflat χ rho δ W cchart bad rlink
    axialDecode member decode δF δQ Cn hδ a b z h inner Daff Kbox Tlarge
    MfRecv MfSend MnRecv MnSend Nrow Ncol Cpath Cpath Ecrow Eccol Lcap
    hr C0 hAC hlive p eP hLift hδQ hδQ1 hCnGeo hδpos hδt hχ0 hM hL2 hp hJ hLarge hSize hodd hcap
    hMember hR hWeak hRowner hBowner hRfine hDaff hDframe ht hW htT hVeryNoise hTc hfit hsmallTc hcdc hbc0
    hMfRecv hMfSend hMnRecv hMnSend hNrow hNcol hC hC hEcrow hEccol hL
    hMFr hMFc hMNr hMNc hNr hNc hrow hcol hECr hECc hell δc
  have hFactor:0≤CarryFactor:=by
    unfold carryCap
    positivity
  have hV:0≤CarryCap:=mul_nonneg hFactor ht.le
  have hk:0≤k:=by unfold actualOldFullBoxCoef432 actualOldFrameBoxConstant432; positivity
  have hCf:0≤Cf:=by positivity
  have hCB:0≤CnoiseLoss:=by positivity
  have hCa:0≤Ca:=by positivity
  exact actualOldReverseHeldTaggedLocalMagnitudeTotalPhysical432 T steps row v cutC cut r tree Sf Sn Bad
    UF dchart cfrozen χfrozen used unused y hy covered j0 β Aflat χ rho δ W cchart bad rlink
    axialDecode member decode δF δQ Cn hδ a b z h inner Daff Kbox Tlarge
    hr hBad hodd hδpos hχ C0 hAC hlive
    δc Lcap MfSend MnSend Cpath Cf CnoiseLoss Ca CarryCap E Bdef c
    hcd hκ hcdc hbf ht hs hTc hfit hL hMfSend hMnSend hC hδc hbc hδf hW hc
    hell hMf hMn hpreQuad hpreLinear hpreOmit hpreNoise hrow hcol hd
    hδt hχ0 hlog hRad p eP hLift hδQ hδQ1 hCnGeo hM hL2 hp hJ hLarge hSize hcap hMember hR hRbox hWeak
    hT htT hWT hVeryNoise hCountW hCountF hCountB hCountC hV hCarry
    hSmall hDef hNoLarge hCf hCB hCa hFine hNoise hLargeFine hLargeNoise hNumericalAffected
    hDelayedUnaffected μ hμ hBoxSmall hMedium hFineMag hNoiseMag hFlagSmall
end
end Step17Source.Occupied.Marked
