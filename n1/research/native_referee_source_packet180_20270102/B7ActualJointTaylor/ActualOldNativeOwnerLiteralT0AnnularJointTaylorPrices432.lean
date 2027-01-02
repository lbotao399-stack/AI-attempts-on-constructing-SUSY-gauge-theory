import ActualOldNativeOwnerLiteralT0AnnularNoiseTaylor432
import ActualOldNativeOwnerLiteralT0AnnularFineTaylor432
import ActualOldNativeLiteralT0StageSupportBudget432
import ActualOldUniformEllCoverRetry432
import ActualOldNativeC3ScheduledPositive432
import ActualOldUniformRowChoiceProducer432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualCompulsoryOwnerFinal851
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualOwnerEnergyExponential851 XuGap.ActualSelectedEnergyRoster851 XuGap.ActualInnerUnionReserve851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b7TaylorJointrootSeedGeoNUnique20270102AnnularNoise : NeZero N.val:=⟨N.ne_zero⟩
local instance b7TaylorJointrootSeedGeoMUnique20270102AnnularNoise : NeZero M.val:=⟨M.ne_zero⟩
local instance b7TaylorJointrootSeedGeoMetricUnique20270102AnnularNoise : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "TagA"=>ActualOldNativeT0AxialTag432 step.L step.J
local notation "TagB"=>ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:PS M.val→FrameOrder)(V:Config M.val)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "axialDecode"=>fun (_:PS M.val) (x:ActualOldNativeT0AxialTag432 step.L step.J)=>x
local notation "member"=>fun (_:Link M.val) (x:ActualOldNativeT0BondTag432 step.L step.J)=>x.val
local notation "decode"=>fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J
variable (δF δQ Cn:ℝ)(aInput:PS M.val→ActualOldNativeT0AxialTag432 step.L step.J)(bInput:Link M.val→ActualOldNativeT0BondTag432 step.L step.J)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar aInput bInput hδQ
variable (J0:ℕ)(κmin D0:ℝ)(steps:List ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0
local notation "η"=>actualOldNativeScheduledFiveRate432 J0 step.J κmin D0
local notation "Kf"=>actualOldNativeScheduledMfCap432 J0 step.J κmin D0
local notation "Kn"=>actualOldNativeScheduledMnCap432 J0 step.J κmin D0
local notation "Kc"=>actualOldNativeScheduledNCap432 J0 step.J κmin D0
local notation "Ke"=>actualOldHistUniformEllCap432 J0 κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0)
local notation "Kroute"=>(step.L+8*actualOldNativeT0Radius432 step.L step.J:ℕ)
local notation "Ggeo"=>actualOldNativeLiftGeom432 η
local notation "Hgeo"=>actualOldNativeLiftGeom432 (η/2)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (Bad:Finset (NativeSite M.val))
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance b7TaylorJointrootSeedGeoActUnique20270102AnnularNoise : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
variable (y:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites0 r
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
local notation "Uheld"=>actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z


local notation "Qheld"=>rawPredictor432 G Uheld aInput bInput hδQ
local notation "X"=>registeredOrdinaryInput S step row v Uheld Ubar V Qheld cut

local notation "D"=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aInput bInput hδQ steps row v cut Uheld
local notation "fine"=>actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L
local notation "noise"=>actualOldNativeOwnerNoiseAnchor432 (M:=M)
local notation "coarse"=>actualOldNativeOwnerCoarseAnchor432 (M:=M)
local notation "compl"=>actualOldNativeOwnerComplementAnchor432 (M:=M)
local notation "affine"=>fun h b=>actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)
local notation "w"=>fun (_:H)=>(1/384:ℝ)
local notation "selected"=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites0 r tag
local notation "current"=>actualOldNativeCanonicalHeldCurrentPoint432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
local notation "mean"=>actualOldNativeCanonicalMeanAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "frozen"=>(Finset.univ:Finset (Link N.val)).filter fun e=>actualFrozenLink sites0 step.L r tree e=true
local notation "fsite"=>fun (e:Link N.val)=>nativeCenteredParent (m:=M.val) step.L e.1
variable (sg:ℂ)
local notation "DeTy"=>Link N.val
local notation "anchorsDe"=>actualOldNativeDetPhysicalAnchors432 (m:=M.val) step.L
local notation "Aflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn aInput bInput hδQ steps row v cut tag r dchart cfrozen χfrozen
local notation "detLog"=>actualOldNativeInstalledDetLocalExponent432 (N:=N) (M:=M) step.L sites0 r tree A0 Aflat
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "bad"=>actualOldNativeFineBad432 Uheld v.t
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "rlink"=>actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites0 r A0 (Real.sqrt y)⁻¹ z

open XuGap.ActualAnnularAffineReserve851 XuGap.ActualPhysicalRowsBuild851
open XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaParent851
local notation "P0"=>actualOldNativeT0Radius432 step.L step.J
local notation "Dn"=>(2*(Kroute/step.L)+4:ℕ)
local notation "Gh" h:arg=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut Uheld
local notation "Mread"=>3*((2*((Fintype.card (I×I×FrameOrder)+Fintype.card (I×FrameOrder))*Kroute)+
  Fintype.card TagB*step.L:ℕ):ℝ)

open XuGap.ActualPhysicalFlatSymbolEntry851
local notation "Eta0"=>actualOldHistUniformContourWidth432 J0 κmin row/2
local notation "W0"=>2*cchart+cfrozen
local notation "R0"=>3*(Fintype.card HistTwo:ℝ)*Ke*actualOldNativeLiftGeom432 Eta0
local notation "V0"=>(Fintype.card (HistTwo×Fin 3):ℝ)*(Ke*(8/Eta0)*actualOldNativeLiftGeom432 (Eta0/2))*2*W0
local notation "EF"=>max (Real.sqrt (row).cdfine*(96*(2*W0)^2)) (R0*(96*(2*W0)^2)+V0)
local notation "Cα"=>12*(2*(Dn:ℝ)+2)
local notation "EB"=>fun Cd:ℝ=>Real.sqrt step.κ*3*((875*(Kroute:ℝ)^2+38*Kroute)*Cα^2+
      (875*(Kroute:ℝ)^2+38*Kroute)*(Cα+4*W0)^2+
      5*(Kroute:ℝ)*((6*W0)^2+2*(6*W0)*Cα)+Mread*(2*W0)*Cd*Cα)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites0 r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites0 r tree
local notation "curA"=>actualOldNativeCanonicalHeldAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
theorem actualOldNativeOwnerLiteralT0AnnularJointTaylorPrices432(bInputc:ℂ)
    (hBadEq:Bad=actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut)
    (hSites:sites0=generatedSeedSites Xbar step.L id Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hcchart:0<cchart)
    (hχ:∀u,4≤u→χ u=0)
    (hOwner:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport bInputc o≠0)
    (hSupportCut:Classical.choose (actualOldNativeLiteralT0StageSupportBudget432 step)≤r)
    (hCut:(cut:ℝ)/(step.L:ℝ)≤r)
    (hL:2≤step.L)(hOdd:step.L%2=1)(hM:1<M.val)
    (hPeriod:2*(2*step.L+2*Kroute+2)+2<N.val)(hNoisePeriod:2*Dn+2<M.val)
    (hsmall:3*(Kroute:ℝ)*(6*v.t*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<1)
    (hpass:3*(Kroute:ℝ)*(6*v.t*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<δF)
    (hd:dchart≤1)(hf:0<cfrozen)
    (hChart:actualOldNativeRelativeCopyConstant432 step.L Kroute (2*Wth)*v.t<dchart)
    (hscale:(Real.pi/2)*actualOldNativeRelativeCopyConstant432 step.L Kroute (2*Wth)≤cfrozen)
    (hFrozen:∀s:ℝ,0≤s→s≤1→χfrozen s=1)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hFB:δF≤actualOldNativeRawBorelUniformThreshold432)
    (R Cd:ℝ)(hTc0:0≤v.tc)(hTc:v.tc≤2*v.t)
    (hCd:0≤Cd)
    (hPrice:∀k:Fin 3,actualOldNativeAnnularSameBorelDQPricePredicate432 (step:=step)
      (actualOldNativeT0Root432 step.L step.J) (actualOldNativeT0Member432 step.L step.J)
      Kroute k R Cd)
    (hRad:6*v.tc*(2*(Dn:ℝ)+2)≤R)
    (hSmallN:25*(Kroute:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*(2*cchart+cfrozen)*v.t)<1)
    (hPassN:3*(Kroute:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*(2*cchart+cfrozen)*v.t)<δF)
    (hPassQ:(25*(Kroute:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*(2*cchart+cfrozen)*v.t))^2/2<δQ)
    (hDir:6*(2*cchart+cfrozen)*v.t≤1)
    (hAdm:ActualHistUniformAdmission432 J0 steps)(hJ0:1≤J0)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ):
    let Etay:=max EF (EB Cd)*v.t^2
    (∀h f,outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o) (fine h f)=true→
      ∀i c,sf h f=true→|trueFineResidual (Xh h) f i c-curA h (.inl (f,i,c))/Real.sqrt (1/384:ℝ)|≤Etay) ∧
    (∀h e,outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o) (noise h e)=true→
      ∀c,sb h e=true→|trueNoiseResidual (Xh h) e c-curA h (.inr (e,c))/Real.sqrt (1/384:ℝ)|≤Etay):=by
  intro Etay
  obtain ⟨B,hB0,hB,hReadF,hReadN,hBudget,hCoarse,hReach⟩:=(Classical.choose_spec (actualOldNativeLiteralT0StageSupportBudget432 step)).2 r cut hSupportCut hCut
  have hRow:ActualOldHistUniformRowChoice432 J0 κmin row:=
    actualOldHistAdjacentRowFineChoice432 J0 step.J κmin
      (actualOldNativeC3StageSigma432 J0 κmin D0) (actualOldNativeC3StageSigma432 step.J κmin D0)
      (actualOldNativeC3ScheduledGamma432 J0 step.J κmin D0)
      (actualOldNativeC3ScheduledRootBounds432 J0 step.J κmin D0) hmin
      (actualOldNativeC3StageSigmaPositive432 J0 κmin D0).le
  have hFour:=actualOldUniformEllCover432 J0 steps hAdm hJ0 κmin hmin hκ row hRow
  have hη0:0<Eta0:=by linarith [hFour.1]
  have hFine:=actualOldNativeOwnerLiteralT0AnnularFineTaylor432 (hNM:=hNM) order V δF δQ Cn aInput bInput hδQ
    J0 κmin D0 steps v cut Sf Sn id Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart selectedK Xsupport
    bInputc hSites o hr hδ ht hδsmall hW hcchart hχ hOwner B hB hReadF hBudget hReach hL hOdd hM hPeriod hsmall hpass
    hd hf hChart hscale hFrozen Eta0 Ke hη0 hFour.2.1 hFour.2.2.1
  have hNoise:=actualOldNativeOwnerLiteralT0AnnularNoiseTaylor432 (hNM:=hNM) order V δF δQ Cn aInput bInput hδQ
    J0 κmin D0 steps v cut Sf Sn Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart selectedK Xsupport
    bInputc hBadEq hSites o hr hδ ht hδsmall hW hcchart hχ hOwner B hB hReadN hBudget hCoarse hL hOdd hM hPeriod hNoisePeriod
    hsmall hpass hd hf hChart hscale hFrozen hδF hF hFB 2 R Cd (by norm_num) hTc0 hTc hCd hPrice hRad hSmallN hPassN hPassQ hDir
  constructor
  · intro h f hOut i c hsel
    exact (hFine h f i c hOut hsel).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg v.t))
  · intro h e hOut c hsel
    have hn:=hNoise h e c hOut hsel
    have hC:6*(2:ℝ)*(2*(Dn:ℝ)+2)=Cα:=by ring
    rw [hC] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg v.t))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLiteralT0AnnularJointTaylorPrices432
