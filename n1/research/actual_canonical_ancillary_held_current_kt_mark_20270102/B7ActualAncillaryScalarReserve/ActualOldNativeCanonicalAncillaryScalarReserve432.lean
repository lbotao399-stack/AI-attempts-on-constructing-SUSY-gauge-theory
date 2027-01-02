import ActualOldNativeCanonicalAncillaryValues432
import ActualOldNativeCanonicalAncillaryCounts432
import ActualOldNativeCanonicalAncillaryAbsorption432
import ActualOldNativeCanonicalHeldInstalledOwnerComplex432
import OriginalActualGeneratedOwnerData851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap
open XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualAncillaryLikelihood851 XuGap.ActualCompulsoryScalarProduct851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualOwnerEnergyExponential851
  XuGap.ActualSelectedEnergyRoster851 XuGap.ActualGeneratedMandatorySplit851
  XuGap.ActualSeedOwnerCardinality851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b7OwnerFinalN34_AncFinal : NeZero N.val:=⟨N.ne_zero⟩
local instance b7OwnerFinalM34_AncFinal : NeZero M.val:=⟨M.ne_zero⟩
local instance b7OwnerFinalMetric34_AncFinal : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b7OwnerFinalNonempty34_AncFinal : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (Bad:Finset (NativeSite M.val))
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))(tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance b7OwnerFinalAct34_AncFinal : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
variable (y:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites0 r
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
local notation "Uheld"=>actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z


local notation "Qheld"=>rawPredictor432 G Uheld a β hδQ
local notation "X"=>registeredOrdinaryInput S step row v Uheld Ubar V Qheld cut

local notation "D"=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut Uheld
local notation "fine"=>actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L
local notation "noise"=>actualOldNativeOwnerNoiseAnchor432 (M:=M)
local notation "coarse"=>actualOldNativeOwnerCoarseAnchor432 (M:=M)
local notation "compl"=>actualOldNativeOwnerComplementAnchor432 (M:=M)
local notation "affine"=>fun h b=>actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)
local notation "w"=>fun (_:H)=>(1/384:ℝ)
local notation "selected"=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites0 r tag
local notation "current"=>actualOldNativeCanonicalHeldAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
local notation "mean"=>actualOldNativeCanonicalMeanAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "frozen"=>(Finset.univ:Finset (Link N.val)).filter fun e=>actualFrozenLink sites0 step.L r tree e=true
local notation "fsite"=>fun (e:Link N.val)=>nativeCenteredParent (m:=M.val) step.L e.1
local notation "sg"=> (actualOldNativeHaarGaussianConstant432 y:ℂ)
local notation "De"=>Link N.val
local notation "anchorsDe"=>actualOldNativeDetPhysicalAnchors432 (n:=N.val) (m:=M.val) step.L
local notation "Aflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a β hδQ steps row v cut tag r dchart cfrozen χfrozen
local notation "detLog"=>actualOldNativeInstalledDetLocalExponent432 (N:=N) (M:=M) step.L sites0 r tree A0 Aflat
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "bad"=>actualOldNativeFineBad432 Uheld v.t
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "rlink"=>actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites0 r A0 (Real.sqrt y)⁻¹ z




/-- Direct original installed owner bound. The actual full energy receiver
pays the one selected 384-channel raw-plus-affine reserve; ancillary counts
are the same original generated sites, one physical frozen/det link and five
tag keys per parent. No new ancillary numerical callback. Source-only until
native. -/
theorem actualOldNativeCanonicalAncillaryScalarReserve432
    (βc:ℂ)(o:originalFullSeedComponent851 sites0 r)
    (hSites:sites0=generatedSeedSites Xbar step.L id Sf Sn Bad)
    (hr1:1≤r)(hy:1≤y)(m C:ℝ)(hm:0<m)(hC:0≤C)
    (hA:(fullSelectedGram Win A0-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hF:(Aflat-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hr:∀i,∑j,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hc:∀j,∑i,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hχ:∀u,0≤χ u∧χ u≤1)(hρ:∀u,0≤rho u∧rho u≤1)
    (bRad:ℕ)(hb:500*r≤(bRad:ℝ))(x B0 Sval c cS:ℝ)
    (hx:1≤x)(hB0:0≤B0)(hb0:(bRad:ℝ)≤B0*x^2)
    (hxg:x=Real.log (1/(Real.sqrt y)⁻¹))
    (ht:v.t=(Real.sqrt y)⁻¹*Sval)(hβ:(1/2:ℝ)≤βc.re*((Real.sqrt y)⁻¹)^2)
    (hcpos:0<c)(hcS:0<cS)(hlog:20≤Real.log x)
    (hSize:4*(actualOldNativeCanonicalOwnerGLinear432*(4*(step.L:ℝ)^4*4*(2*B0+1)^4)+
        (3*C/(2*m))*(4*(step.L:ℝ)^4*4*(2*B0+1)^4)+
        ((Fintype.card TagA:ℝ)+Fintype.card TagB)*(5*(4:ℝ)*(2*B0+1)^4))/(c*cS^2)≤x)
    (hS:cS*Real.exp ((Real.log x)^2/4)≤Sval):
    let Gcap:=actualOldOwnerChartG432 (1/(2*Real.pi^2)) (Real.sqrt y)⁻¹
    let Pcap:=3*C/(2*m)
    let Hcap:ℝ:=Fintype.card TagA+Fintype.card TagB
    let Bf:=actualOldOwnerAuxPhysicalCount432 step.L bRad 4
    let Bt:=actualOldOwnerAuxTagCount432 bRad 4
    let anchorsPr:=actualOldNativeOwnerProfileAnchors432 X step.L covered active
    let kindPr:ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val→OriginalShortMandatoryKind851:=actualOldNativeOwnerProfileKind432
    let profile:=actualOldNativeOwnerProfileValue432 X χ rho δ Wth cchart Sf Sn covered bad active rlink
    let likelihood:ActualOldNativeReverseLikelihoodKey432 M.val→ℝ:=actualOldNativeRawReverseLikelihoodKey432 G Uheld a β
    let Sc:ℂ:=compulsorySc (generatedFrozenRows sites0 r o frozen fsite) (generatedDetRows sites0 r o anchorsDe)
      (generatedProfileRows sites0 r o kindPr anchorsPr) sg detLog profile*
      (∏ l∈generatedLikelihoodRows sites0 r o actualOldNativeReverseLikelihoodAnchors432,(likelihood l:ℂ))
    ‖Sc‖≤Real.exp (βc.re*c*v.t^2*(nativeOwnerCount sites0 r o:ℝ)/2):=by
  intro Gcap Pcap Hcap Bf Bt anchorsPr kindPr profile likelihood Sc
  classical
  let g:ℝ:=(Real.sqrt y)⁻¹
  have hg:0<g:=by dsimp [g];positivity
  have hg1:g≤1:=by
    dsimp [g]
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by simpa using hy))
  have hβ0:0≤βc.re:=by
    change (1/2:ℝ)≤βc.re*g^2 at hβ
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg g)]
  have hval := actualOldNativeCanonicalAncillaryValues432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z χ rho δ Wth cchart
    selectedK Xsupport hy m C hm hC hA hF hr hc hχ hρ
  dsimp only at hval
  obtain ⟨hG,hP,hH,hsg,hdet,hprofile,hl⟩:=hval
  have hcounts : ((generatedFrozenRows sites0 r o frozen fsite).card:ℝ)≤Bf*(nativeOwnerCount sites0 r o:ℝ) ∧
      ((generatedDetRows sites0 r o anchorsDe).card:ℝ)≤Bf*(nativeOwnerCount sites0 r o:ℝ) ∧
      ((generatedLikelihoodRows sites0 r o (actualOldNativeReverseLikelihoodAnchors432 (m:=M.val))).card:ℝ)≤Bt*(nativeOwnerCount sites0 r o:ℝ):=by
    exact actualOldNativeCanonicalGeneratedAncillaryCountsSameSites432 (n:=N.val) (m:=M.val) Xbar Sf Sn Bad r step.L sites0 hSites
      bRad hr1 step.hL hNM hb o frozen
  have hAbsorb:Gcap*Bf+Pcap*Bf+Hcap*Bt≤βc.re*c*v.t^2/2:=
    actualOldNativeCanonicalAncillaryAbsorption432 step.L bRad x B0 Pcap Hcap g v.t Sval βc.re c cS
      hx hB0 hb0 hP hH hg hg1 hxg ht hβ hcpos hcS hlog hSize hS
  have hSc:‖Sc‖≤Real.exp ((Gcap*Bf+Pcap*Bf+Hcap*Bt)*(nativeOwnerCount sites0 r o:ℝ)):=by
    exact actualAncillaryWithLikelihood _ _ _ _ sg detLog profile likelihood Gcap Pcap Hcap Bf Bf Bt _
      hG hP hH hsg (fun d _=>hdet d) (fun l _=>hprofile l)
      (fun l _=>(hl l).1) (fun l _=>(hl l).2) hcounts.1 hcounts.2.1 hcounts.2.2
  apply hSc.trans
  apply Real.exp_le_exp.mpr
  have hh:=mul_le_mul_of_nonneg_right hAbsorb (Nat.cast_nonneg (nativeOwnerCount sites0 r o))
  linarith only [hh]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAncillaryScalarReserve432
