import ActualOldReverseHeldTaggedMagnitudeEnergyReceipt432
import ActualOldReverseHeldTaggedGeneratedOwnerNumerics432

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
open ActualChosenSeedSector851 ActualInnerOwnerRefinement851 ActualInnerUnionMagnitude851
  ActualOwnerAllFlaggedMagnitude851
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
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)
variable (cut:ℕ)(r:ℝ)(tree:Link N.val→Bool)
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "Ref" => actualOldAllChannelCopiedInput432 T steps row v V cutC hnz cut
local notation "Xref" => Ref h0
local notation "sites" => generatedSeedSites Xref step.L (fun x=>x) Sf Sn Bad
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
variable (used:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Rows0" => actualOldOrdinarySelectedRowsOnPhysicalChart432 T steps row v cutC hnz cut
  sites r tree UF dchart cfrozen χfrozen
local notation "Held" => actualOldOrdinaryNativeHeldChart432 N M step.L V sites r tree
  Rows0 used UF unused y hy cutF
variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered:Site N.val→Bool)
local notation "Geo" => actualOldReverseHeldTrueOwnerGeometry432 T steps row v cutC hnz cut sites r tree anchorsTag covered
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

/-- One actual generated owner at its genuine selected held z,
not a supplied arbitrary hNum table. The actual E and Loss keep
the additional single physical held-output magnitude term, with
unchanged same-law ancillary and count budget. -/
def actualOldReverseHeldTaggedMagnitudeNumerics432
    (z:used→ℝ)(C0:originalFullSeedComponent851 sites r)(hr:1≤r)
    (bRad Ninc:ℕ)(hL:0<step.L)(hb:500*r≤(bRad:ℝ))(hi:∀s,(sites s).card≤Ninc)
    (hMemberLift:∀e d,(T.sites h0).lift (member e (decode e d))=
      actualFirstVariableOffset step.L step.J d)
    (hAxialComplete:∀y,Function.Surjective (axialDecode y))
    (hPatchLift:Function.Injective (T.sites h0).lift)
    (hPatchSite:∀y,Function.Injective ((RawGeo).site y))
    (hAnch:∀l,anchorsTag l⊆actualOldReverseLikelihoodAnchors432 l)
    (hne:∀p,¬rawSiteOK432 (RawGeo) ((Held).rawNative z) p→∃i,rawSiteEligible432 (RawGeo) ((Held).rawNative z) p i)
    (hχ:∀u,0≤χ u∧χ u≤1)(hρ:∀u,0≤rho u∧rho u≤1)
    (m0 M0:ℝ)(hm0:0<m0)(hM0:m0≤M0)(hA:(Amat).PosDef)(hAf:Aflat.PosDef)
    (hl:((Amat)-m0•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hu:(M0•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)-(Amat)).PosSemidef)
    (hlf:(Aflat-m0•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (huf:(M0•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)-Aflat).PosSemidef)
    (g:ℝ)(hj:0<j0)(hg:0<g)(hg1:g≤1)(hβ:β≠0)(hβcap:‖β‖≤3/g^2)
    (xlog B0 Sval c cS E Loss:ℝ)(hx:1≤xlog)(hlog:xlog=Real.log (1/g))
    (hB:0≤B0)(hBcap:(bRad:ℝ)≤B0*xlog^2)(ht:v.t=g*Sval)
    (hRe:(1/2:ℝ)≤β.re*g^2)(hc:0<c)(hcS:0<cS)(hslow:20≤Real.log xlog)
    (hSize:let H0:ℝ:=(Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)
      let F0:=4*(step.L:ℝ)^4*Ninc*(2*B0+1)^4
      let T0:=5*(Ninc:ℝ)*(2*B0+1)^4
      4*(actualOldOwnerComplexChartG0_432 j0*F0+actualOldOwnerPairedLogP432 m0 M0*F0+
        H0*T0)/(c*cS^2)≤xlog)
    (hS:cS*Real.exp ((Real.log xlog)^2/4)≤Sval)
    (μ:ℝ)(hμ:0≤μ)
    (hEnergy:
      (∀h,E≤rawOwnedEnergy (actualInnerUnionMask sites r C0)
        ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h)) ∧
      (-Loss≤∑h,((1/384:ℝ)*rawOwnedEnergy
        (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
        ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h)+
        negativeAffine (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
          ((Geo).affine h) ((Geo).selected h) ((Val).cur z h))) ∧
      c*v.t^2*(nativeOwnerCount sites r C0:ℝ)+
        μ*v.t*ownedFlaggedMagnitude Xref (actualInnerUnionMask sites r C0) (fun f=>toNativeSite f.1)≤E-Loss)
    (cap:ℝ)(hcap:2*r≤10*r-cap)
    (hFpot:∀h p e,e∈actualOldOrdinaryPhysicalFinePotential432 cutF h cut p→
      dist ((Geo).fine h p) (nativeCenteredParent (m:=M.val) step.L e.1)≤cap)
    (hBpot:∀h p e,e∈T.physicalDQReads h p→
      dist ((Geo).noise h p) (nativeCenteredParent (m:=M.val) step.L e.1)≤cap):
    {n:GeneratedOwnerNumerics sites r C0 (Geo).fine (Geo).noise (Geo).coarse (Geo).compl (Geo).affine
      ((Val).rows z) (Geo).w (Geo).selected ((Val).cur z) ((Val).mean z) β Frozen (Geo).fsite
      ((Val).sg z) (Geo).anchorsDe anchorsTag (Geo).anchorsPr (Geo).kindPr
      ((Val).detLog z) ((Val).likelihood z) ((Val).profile z) c v.t //
      c*v.t^2*(nativeOwnerCount sites r C0:ℝ)+
      μ*v.t*ownedFlaggedMagnitude Xref (actualInnerUnionMask sites r C0) (fun f=>toNativeSite f.1)≤n.E-n.L}:=by
  classical
  have htc:(Moving z h0).t=v.t:=rfl
  have ha:=actualOldOwnerAncillaryPhysicalReceipts432 (TagA:=TagA)(TagB:=TagB)
    sites r hr C0 bRad Ninc step.L hL hNM hb hi Frozen (Moving z h0) (Ref h0)
    χ rho δ W cchart Sf Sn covered (bad z) Active (rlink z) hχ hρ
    (Amat) Aflat (Windows0) (Windows0) m0 M0 hm0 hM0 hA hAf hl hu hlf huf
    j0 g hj hg hg1 β hβ hβcap xlog B0 Sval c cS hx hlog hB hBcap
    (htc.trans ht) hRe hc hcS hslow hSize hS
  obtain ⟨hG,hP,hsg,hdet,hprofile,hFrozen,hDet,hAbsorb⟩:=ha
  have hReβ:0≤β.re:=by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg g)]
  have hNoInner:∀h p,actualInnerUnionMask sites r C0 ((Geo).affine h p)=true→(Geo).selected h p=false:=by
    intro h p hp
    exact actualOldReverseSignedChartNoInner432 (Ref) cutF cutC sites r cap step.L hcap tree
      (fun h=>actualOldOrdinaryPhysicalFinePotential432 cutF h cut) T.physicalDQReads
      (fun _ p=>p.1) (fun _=>(1/384:ℝ)) Frozen (Geo).fsite (Geo).anchorsDe anchorsTag
      (Geo).anchorsPr (Geo).kindPr hFpot hBpot C0 h p hp
  have hw:∀h,0≤(Geo).w h:=by intro h; change 0≤(1/384:ℝ); norm_num
  have hcount:Fintype.card H=384:=by decide
  have hsum:∑h,(Geo).w h=1:=by
    change (∑h:H,(1/384:ℝ))=1
    simp [hcount]
    norm_num
  have hMagNonneg:0≤ownedFlaggedMagnitude Xref (actualInnerUnionMask sites r C0) (fun f=>toNativeSite f.1):=by
    unfold ownedFlaggedMagnitude flaggedMagnitude
    exact Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _)
  have htv:0≤v.t:=by rw [ht]; exact mul_nonneg hg.le ((show 0≤cS*Real.exp ((Real.log xlog)^2/4) by positivity).trans hS)
  have hReserve:c*v.t^2*(nativeOwnerCount sites r C0:ℝ)≤E-Loss:=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hμ htv) hMagNonneg)).trans hEnergy.2.2
  let n:=actualOldReverseGeneratedOwnerNumericsWithPhysicalLikelihood432 step.J sites r hr C0 bRad Ninc hb hi
    anchorsTag hAnch SiteOK Eligible BondOK decode () ((Held).rawNative z) a b hne
    (Geo).fine (Geo).noise (Geo).coarse (Geo).compl (Geo).affine
    ((Val).rows z) (Geo).w (Geo).selected ((Val).cur z) ((Val).mean z) β Frozen (Geo).fsite
    ((Val).sg z) (Geo).anchorsDe (Geo).anchorsPr (Geo).kindPr ((Val).detLog z) ((Val).profile z)
    c v.t E Loss (actualOldOwnerComplexChartG432 j0 g) (actualOldOwnerPairedLogP432 m0 M0)
    (actualOldOwnerAuxPhysicalCount432 step.L bRad Ninc) (actualOldOwnerAuxPhysicalCount432 step.L bRad Ninc)
    hReβ hw hsum hNoInner hEnergy.1 hEnergy.2.1 hReserve
    hG hP hsg hdet hprofile hFrozen hDet (by simpa [htc] using hAbsorb)
  refine ⟨n,?_⟩
  change _≤E-Loss
  exact hEnergy.2.2
end
end Step17Source.Occupied.Marked

