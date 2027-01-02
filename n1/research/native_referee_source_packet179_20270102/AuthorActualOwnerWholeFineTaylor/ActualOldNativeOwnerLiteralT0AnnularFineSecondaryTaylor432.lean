import ActualOldNativeOwnerLocalHeldPlateauArc432
import ActualOldNativeAnnularRowParentBallSupport432
import ActualOldNativeAnnularSignedSecondaryReadRadius432
import ActualOldNativeCanonicalHeldFinePrimaryThinTaylor432
import ActualOldNativeCanonicalHeldFineSecondaryThinTaylor432
import ActualOldNativeCanonicalHeldLocalEllRelativeVariation432
import ActualOldNativeLiteralT0OwnerWeakRouteBounds432
import ActualOldNativeAllChannelLiteralT0432
import ActualOldNativeSameCutRowCap432
import OriginalActualAnnularAffineReserve851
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
local instance rootSeedGeoNUnique20270102AnnularFineSecondaryV29 : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102AnnularFineSecondaryV29 : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102AnnularFineSecondaryV29 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance rootSeedGeoActUnique20270102AnnularFineSecondaryV29 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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

/-! The actual selected held owner factor, same literal seed sites
and signed physical face corner. A nearby strong original row must
be aInput chosen fine seed and force the H200 point into the actual inner union,
provided this same installed owner factor is nonzero. No global
sector nonzero or signed raw predictor recomputation. -/
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut Uheld

open XuGap.ActualAnnularAffineReserve851 XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalRowsBuild851
local notation "P0"=>actualOldNativeT0Radius432 step.L step.J
/- Same actual annular fine owner, selected primary and secondary errors on
the true local parent ball. The actual same held/frozen arc is paid by
Eq10.6, all original secondary terminal faces are weak by the same installed
owner H200/inner contradiction, and the literal retained ell coefficient
variation is bounded by the full lift first moment. -/
include aInput bInput in
theorem actualOldNativeOwnerLiteralT0AnnularFineSecondaryTaylor432 (bInputc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hcchart:0<cchart)
    (hχ:∀u,4≤u→χ u=0)
    (hOwner:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport bInputc o≠0)
    (B:ℝ)(hB:actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P0≤B)
    (hReadBudget:(((cut+5)/step.L+1:ℕ):ℝ)≤B)
    (hBudget:B+(((2*step.L+2*Kroute+2+2)/step.L+1:ℕ):ℝ)≤2*r)
    (hReach:(cut:ℝ)/(step.L:ℝ)+1≤2*r)
    (hL:2≤step.L)(hOdd:step.L%2=1)(hM:1<M.val)
    (hPeriod:2*(2*step.L+2*Kroute+2)+2<N.val)
    (hsmall:3*(Kroute:ℝ)*(6*v.t*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<1)
    (hpass:3*(Kroute:ℝ)*(6*v.t*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<δF)
    (hd:dchart≤1)(hf:0<cfrozen)
    (hChart:actualOldNativeRelativeCopyConstant432 step.L Kroute (2*Wth)*v.t<dchart)
    (hscale:(Real.pi/2)*actualOldNativeRelativeCopyConstant432 step.L Kroute (2*Wth)≤cfrozen)
    (hFrozen:∀s:ℝ,0≤s→s≤1→χfrozen s=1)
    (η0 Kc0:ℝ)(hη:0<η0)(hKc:0≤Kc0)
    (hFour:∀zz i j,|actualPhysicalFourierCoefficient
      (restrictActualRealMomentum (actualEllSymbol S (row).σfine (row).cdfine (row).fineRoot)) zz i j|≤
      Kc0*Real.exp (-η0*(actualOrdinaryEllCoverLength432 zz:ℝ))):
    let W0:=2*cchart+cfrozen
    let R0:ℝ:=(3*(Fintype.card HistTwo:ℝ)*Kc0)*actualOldNativeLiftGeom432 η0
    let V0:ℝ:=(Fintype.card (HistTwo×Fin 3):ℝ)*(Kc0*(8/η0)*actualOldNativeLiftGeom432 (η0/2))*2*W0
    let E:=max (Real.sqrt (row).cdfine*(96*(2*W0)^2)) (R0*(96*(2*W0)^2)+V0)
    ∀h f c,outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o) (fine h f)=true→
      selected h (.inl (f,1,c))=true→
      |trueFineResidual (Xh h) f 1 c-(current h (.inl (f,1,c)))/Real.sqrt (1/384:ℝ)|≤E*v.t^2:=by
  intro W0 R0 V0 E h f c hOut hsel
  classical
  have hFull:nativeFullH200Mask sites0 r o (fine h f)=true:=by
    cases hh:nativeFullH200Mask sites0 r o (fine h f) with
    | true=>rfl
    | false=>simp [outerOwner,hh] at hOut
  have hInner:actualInnerUnionMask sites0 r o (fine h f)=false:=by
    cases hh:actualInnerUnionMask sites0 r o (fine h f) with
    | false=>rfl
    | true=>simp [outerOwner,hh] at hOut
  obtain ⟨_,hK,hLift,hPLen,hRLen⟩:=actualOldNativeLiteralT0OwnerWeakRouteBounds432 (hNM:=hNM) order
  let ES:=actualOldNativeAnnularRowParentBall432 (N:=N) step.L (fine h f) B
  have hES:∀e∈ES,dist (fine h f) (nativeCenteredParent (m:=M.val) step.L e.1)≤B:=by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hSupp(q:ActualOldOrdinaryNativeCol432 N)(hq:q.1∉ES):
      actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aInput bInput hδQ steps row v V cut (h,.inl (f,1,c)) q=0:=
    actualOldNativeAnnularRowParentBallSupport432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aInput bInput hδQ
      steps row v cut sites0 r tag UF dchart cfrozen χfrozen h (.inl (f,1,c)) P0
      (actualOldNativeAllChannelLiteralT0Lift432 (hNM:=hNM) order) hsel B hB q hq
  have hIn:actualOldNativeAnnularPhysicalReadSet432 h (actualOldNativeAnnularSecondaryReadSet432 f.1 cut)⊆ES:=by
    intro e he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hh:=actualOldNativeAnnularSignedSecondaryReadRadius432 step hNM hOdd h f.1 cut e he
    rw [←actualOldNativeAffineSignedCenteredParent432 step.L hOdd step.hL hNM h f.1] at hh
    have hpa:toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1))=
        nativeCenteredParent step.L (actualOldNativeAffineSignedSite432 h f.1):=by
      funext j; exact fromNativeSiteCoord _ j
    rw [hpa] at hh
    exact hh.trans hReadBudget
  have hArc:=actualOldNativeOwnerLocalHeldPlateauArc432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
    selectedK Xsupport bInputc hSites o hr hδ ht hδsmall hW hcchart hχ hOwner (fine h f) hFull hInner ES B Kroute
    hES hBudget hK hL hM hPeriod hsmall hpass hLift hPLen hRLen hd hf hChart hscale hFrozen
  let ins:ActualFrameInput N.val:=fun q=>actualHeldCoordinate Win A0 (Real.sqrt y)⁻¹ z q+
    actualOldNativeCanonicalFrozenVec432 step.L sites0 r tree V UF dchart cfrozen v.t χfrozen q
  let wloc:=actualOldNativeMarkReadRestriction432 ES ins
  have hw:‖wloc‖≤W0*v.t:=hArc.1
  have hw2:(2*‖wloc‖)^2≤(2*W0*v.t)^2:=by
    apply (sq_le_sq₀ (show 0≤2*‖wloc‖ by positivity)
      (show 0≤2*W0*v.t by positivity)).2
    calc
      2*‖wloc‖≤2*(W0*v.t):=mul_le_mul_of_nonneg_left hw (by norm_num:0≤(2:ℝ))
      _=2*W0*v.t:=by ring
  have hWeak(j:RegisteredFace N.val)(hj:actualOldNativeAnnularSecondaryHit432 f.1 j.1 cut):
      chord ((Xh h).fineGroup j)≤v.t:=by
    have hm:j∈actualOldNativeAffineReachedFineFaces432 cut f:=by
      unfold actualOldNativeAffineReachedFineFaces432
      apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,hj⟩
    by_contra! hStrong
    have hd0:=actualOldNativeReachedFineAnchorDist432 (step:=step) (hNM:=hNM) cut h f j 1 c hm
    have hi:=actualOldNativeH200StrongFineWide432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport bInputc hSites o hr hδ ht hδsmall hχ hOwner h j (fine h f) hFull hStrong (hd0.trans hReach)
    rw [hInner] at hi
    contradiction
  let T0:=restrictActualRealMomentum (actualEllSymbol S (row).σfine (row).cdfine (row).fineRoot)
  let X0:=actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn aInput bInput hδQ steps row v cut Ubar h
  have hrow0:=actualOldNativeSameCutRowCap432 T0 η0 Kc0 hη hKc
    (fun zz i j=>by simpa [actualOldNativeContourLengthEq432] using hFour zz i j)
    (actualOldNativeAffineSignedField432 Ubar h) cut f.1 f.2 c
  have hrow:∑j:RegisteredFace N.val×Fin 3,|X0.ell (f,c) j|≤R0:=by
    refine le_trans ?_ hrow0
    exact le_of_eq (Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _ (fun j=>rfl))
  have hvar0:=actualOldNativeCanonicalHeldLocalEllRelativeVariation432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
    Uheld h f c ES η0 Kc0 hη hKc hFour hIn hArc.2
  have hcoef:0≤(Fintype.card (HistTwo×Fin 3):ℝ)*(Kc0*(8/η0)*actualOldNativeLiftGeom432 (η0/2)):=by
    unfold actualOldNativeLiftGeom432
    positivity
  have hvar:∑j:RegisteredFace N.val×Fin 3,|(Xh h).ell (f,c) j-X0.ell (f,c) j|≤V0*v.t:=by
    refine hvar0.trans ?_
    unfold V0
    calc
      _≤(Fintype.card (HistTwo×Fin 3):ℝ)*(Kc0*(8/η0)*actualOldNativeLiftGeom432 (η0/2))*(2*(W0*v.t)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) hcoef
      _=_:=by ring
  have hR0:0≤R0:=by unfold R0 actualOldNativeLiftGeom432;positivity
  have hV0:0≤V0*v.t:=by unfold V0 W0 actualOldNativeLiftGeom432;positivity
  have hh:=actualOldNativeCanonicalHeldFineSecondaryThinTaylor432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
    Uheld h f c ES hsel hSupp hIn hArc.2 ht.le hWeak R0 (V0*v.t) hR0 hV0 hrow hvar
  refine hh.trans ?_
  calc
    _≤R0*(96*(2*W0*v.t)^2)+(V0*v.t)*v.t:=add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2 (by norm_num)) hR0) le_rfl
    _=(R0*(96*(2*W0)^2)+V0)*v.t^2:=by ring
    _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLiteralT0AnnularFineSecondaryTaylor432
