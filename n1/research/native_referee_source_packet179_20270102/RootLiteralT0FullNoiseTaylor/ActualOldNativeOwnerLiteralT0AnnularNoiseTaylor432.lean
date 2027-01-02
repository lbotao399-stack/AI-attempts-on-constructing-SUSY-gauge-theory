import ActualOldNativeSignedFrameInputNormCore432
import ActualOldNativeOwnerLocalHeldPlateauArc432
import ActualOldNativeLiteralT0OwnerWeakRouteBounds432
import ActualOldNativeAnnularRowParentBallSupport432
import ActualOldNativeOwnerAnnularNoiseCopiedWeakSites432
import ActualOldNativeAnnularT0SignedEndpointQ432
import ActualOldNativeAnnularRawMaskFromRoster432
import ActualOldNativeAnnularRawGoodReadCard432
import ActualOldNativeAnnularRawSineDQTaylorFromActualDQ432
import ActualOldNativeLiteralT0NoiseDQConstants432
import ActualOldNativeAnnularNoiseSineActualScale432
import ActualOldNativeCanonicalHeldNoiseSineTaylor432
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
local instance rootSeedGeoNUnique20270102AnnularNoise : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102AnnularNoise : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102AnnularNoise : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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
local instance rootSeedGeoActUnique20270102AnnularNoise : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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
/- True original selected annular noise row, same literal owner nonzero.
The old local plateau supplies its actual physical insertion, actual Bad
supplies the one proof gauge and weak link values, exact T0 successful
endpoint identity uses its true stored predecessor, and actual physical
quantitative selected DQ pays the quadratic sine remainder. -/
include aInput bInput in
theorem actualOldNativeOwnerLiteralT0AnnularNoiseTaylor432(bInputc:ℂ)
    (hBadEq:Bad=actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut)
    (hSites:sites0=generatedSeedSites Xbar step.L id Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hcchart:0<cchart)
    (hχ:∀u,4≤u→χ u=0)
    (hOwner:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport bInputc o≠0)
    (B:ℝ)(hB:actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P0≤B)
    (hReadBudget:(Dn:ℝ)≤B)
    (hBudget:B+(((2*step.L+2*Kroute+2+2)/step.L+1:ℕ):ℝ)≤2*r)
    (hCoarseBudget:((Dn+2:ℕ):ℝ)≤2*r)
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
    (Ctc R Cd:ℝ)(hCtc:0≤Ctc)(hTc0:0≤v.tc)(hTc:v.tc≤Ctc*v.t)
    (hCd:0≤Cd)
    (hPrice:∀k:Fin 3,actualOldNativeAnnularSameBorelDQPricePredicate432 (step:=step)
      (actualOldNativeT0Root432 step.L step.J) (actualOldNativeT0Member432 step.L step.J)
      Kroute k R Cd)
    (hRad:6*v.tc*(2*(Dn:ℝ)+2)≤R)
    (hSmallN:25*(Kroute:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*(2*cchart+cfrozen)*v.t)<1)
    (hPassN:3*(Kroute:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*(2*cchart+cfrozen)*v.t)<δF)
    (hPassQ:(25*(Kroute:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*(2*cchart+cfrozen)*v.t))^2/2<δQ)
    (hDir:6*(2*cchart+cfrozen)*v.t≤1):
    let W0:=2*cchart+cfrozen
    let Cα:=6*Ctc*(2*(Dn:ℝ)+2)
    let E0:=Real.sqrt step.κ*3*((875*(Kroute:ℝ)^2+38*Kroute)*Cα^2+
      (875*(Kroute:ℝ)^2+38*Kroute)*(Cα+4*W0)^2+
      5*(Kroute:ℝ)*((6*W0)^2+2*(6*W0)*Cα)+Mread*(2*W0)*Cd*Cα)
    ∀h(e:RegisteredBond M.val)(c:Fin 3),
      outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o) (noise h e)=true→
      selected h (.inr (e,c))=true→
      |trueNoiseResidual (Xh h) e c-(current h (.inr (e,c)))/Real.sqrt (1/384:ℝ)|≤E0*v.t^2:=by
  intro W0 Cα E0 h e c hOut hsel
  classical
  have hFull:nativeFullH200Mask sites0 r o (noise h e)=true:=by
    cases hh:nativeFullH200Mask sites0 r o (noise h e) with
    | true=>rfl
    | false=>simp [outerOwner,hh] at hOut
  have hInner:actualInnerUnionMask sites0 r o (noise h e)=false:=by
    cases hh:actualInnerUnionMask sites0 r o (noise h e) with
    | false=>rfl
    | true=>simp [outerOwner,hh] at hOut
  obtain ⟨hLK,hK,hLift,hPLen,hRLen⟩:=actualOldNativeLiteralT0OwnerWeakRouteBounds432 (hNM:=hNM) order
  let ES:=actualOldNativeAnnularRowParentBall432 (N:=N) step.L (noise h e) B
  have hES:∀f∈ES,dist (noise h e) (nativeCenteredParent (m:=M.val) step.L f.1)≤B:=
    fun f hf=>(Finset.mem_filter.mp hf).2
  have hSupp(q:ActualOldOrdinaryNativeCol432 N)(hq:q.1∉ES):
      actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aInput bInput hδQ steps row v V cut (h,.inr (e,c)) q=0:=
    actualOldNativeAnnularRowParentBallSupport432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aInput bInput hδQ
      steps row v cut sites0 r tag UF dchart cfrozen χfrozen h (.inr (e,c)) P0
      (actualOldNativeAllChannelLiteralT0Lift432 (hNM:=hNM) order) hsel B hB q hq
  have hArc:=actualOldNativeOwnerLocalHeldPlateauArc432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn id Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
    selectedK Xsupport bInputc hSites o hr hδ ht hδsmall hW hcchart hχ hOwner (noise h e) hFull hInner ES B Kroute
    hES hBudget hK hL hM hPeriod hsmall hpass hLift hPLen hRLen hd hf hChart hscale hFrozen
  let ins:ActualFrameInput N.val:=fun q=>actualHeldCoordinate Win A0 (Real.sqrt y)⁻¹ z q+
    actualOldNativeCanonicalFrozenVec432 step.L sites0 r tree V UF dchart cfrozen v.t χfrozen q
  let wloc:=actualOldNativeMarkReadRestriction432 ES ins
  let Uloc:=actualOldPhysicalInsertedField432 Ubar wloc
  have hw:‖wloc‖≤W0*v.t:=hArc.1
  let x:=actualOldNativeAffineSignedSite432 h e.1
  let es:=actualOldNativeAffineSignedStored432 h e
  let Vs:=actualOldNativeAffineSignedField432 V h
  let Us:=actualOldNativeAffineSignedField432 Ubar h
  let g0:=actualOldNativeWeakRectangleGauge432 (2*Dn+2) (actualOldNativeWeakBallRoot432 x Dn) V
  let gs:=actualOldNativeWeakRectangleGauge432 (2*Dn+2) (actualOldNativeWeakBallRoot432 e.1 Dn) Vs
  let gf:=fun y:PS N.val=>g0 (physicalParent (m:=M.val) step.L y)
  let gsf:=fun y:PS N.val=>gs (physicalParent (m:=M.val) step.L y)
  let α:=6*v.tc*(2*(Dn:ℝ)+2)
  let β:=2*W0*v.t
  have hβ:0≤β:=by unfold β W0;positivity
  have hα:0≤α:=by unfold α;positivity
  have hβeq:α+2*β=6*v.tc*(2*(Dn:ℝ)+2)+4*(2*cchart+cfrozen)*v.t:=by
    unfold α β W0;ring
  have hSmall':25*(Kroute:ℝ)*(α+2*β)<1:=by rw [hβeq];exact hSmallN
  have hPass':3*(Kroute:ℝ)*(α+2*β)<δF:=by rw [hβeq];exact hPassN
  have hPassQ':(25*(Kroute:ℝ)*(α+2*β))^2/2<δQ:=by rw [hβeq];exact hPassQ
  have hDir':3*β≤1:=by
    unfold β W0
    convert hDir using 1 <;> ring
  have hWeak:=actualOldNativeOwnerAnnularNoiseCopiedWeakSites432 (hNM:=hNM) S row v V Qbar cut Sf Sn Bad sites0 hBadEq hSites
    r hr o h e hOdd hL hTc0 hNoisePeriod hCoarseBudget hOut
  have hRadius:=actualOldNativeAnnularLiteralT0NoiseReadRadius432 (hNM:=hNM) order δF δQ Cn h e hOdd hL
  have hUnsRead:∀f∈actualOldNativeRawGoodBondReads432 G es,chord (actualOldLocalGaugeField432 gf Ubar f)≤α:=by
    intro f hf
    apply hWeak.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hh:=hRadius.1 f hf
    change (nativeSupDist (toNativeSite x) (nativeCenteredParent (m:=M.val) step.L f.1):ℝ)≤(Dn:ℝ) at hh
    exact_mod_cast hh
  have hSigRead:∀f∈actualOldNativeRawGoodBondReads432 (Gh h) e,chord (actualOldLocalGaugeField432 gsf Us f)≤α:=by
    intro f hf
    apply hWeak.2.1
    exact actualOldNativeRawBondReadsFromPhysicalCenter432 (hNM:=hNM) (T h)
      axialDecode member decode δF δQ Cn e.1 e 0 Dn Kroute (by rw [nativeSupSelf]) (by omega)
      hLK hLift hPLen hRLen f hf
  have hLocRead:∀f∈actualOldNativeRawGoodBondReads432 G es,chord (actualOldLocalGaugeField432 gf Uloc f)≤α+2*β:=by
    intro f hf
    have hh:=actualOldNativeAnnularArcWeakLink432 Ubar gf wloc 1 (by simp) f α (hUnsRead f hf)
    simp only [one_smul] at hh
    exact hh.trans (by unfold β; nlinarith [hw,norm_nonneg wloc])
  have hBaseRead:∀f∈actualOldNativeRawGoodBondReads432 G es,chord (actualOldLocalGaugeField432 gf Ubar f)≤α+2*β:=
    fun f hf=>(hUnsRead f hf).trans (by linarith)
  have hMask0:=actualOldNativeAnnularRawMaskFromRoster432 (hNM:=hNM) (T idH) axialDecode member decode
    δF δQ Cn Ubar aInput hδQ es gf Kroute (α+2*β) (by positivity) hSmall' hPass' hPassQ'
    hδF hF hLK hPLen hRLen hBaseRead
  have hMask1:=actualOldNativeAnnularRawMaskFromRoster432 (hNM:=hNM) (T idH) axialDecode member decode
    δF δQ Cn Uloc aInput hδQ es gf Kroute (α+2*β) (by positivity) hSmall' hPass' hPassQ'
    hδF hF hLK hPLen hRLen hLocRead
  have hReadHeld:∀f∈actualOldNativeRawGoodBondReads432 G es,Uloc f=Uheld f:=by
    intro f hf
    apply hArc.2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(hRadius.1 f hf).trans hReadBudget⟩
  have hQ0:=actualOldNativeAnnularT0SignedEndpointQ432 (hNM:=hNM) order δF δQ Cn h Ubar Ubar
    aInput aInput bInput bInput hδQ hδF hF e.1 e.2 hOdd hMask0 (fun _ _=>rfl)
  have hQ1:=actualOldNativeAnnularT0SignedEndpointQ432 (hNM:=hNM) order δF δQ Cn h Uloc Uheld
    aInput aInput bInput bInput hδQ hδF hF e.1 e.2 hOdd hMask1 hReadHeld
  let ws:=actualOldNativeSignedFrameInput432 Ubar h wloc
  have hws:‖ws‖≤β:=by
    calc
      ‖ws‖ ≤ 2*‖wloc‖ := actualOldNativeSignedFrameInputNorm432 Ubar h wloc
      _ ≤ 2*(W0*v.t) := mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 2 by norm_num)
      _ = β := by unfold β; ring
  have hCard0:=actualOldNativeAnnularRawGoodReadCard432 (Gh h) e Kroute
    (fun _ _ i j oo=>hPLen i j oo) (fun _ _ i oo=>hRLen i oo)
  have hCard:3*((actualOldNativeRawGoodBondReads432 (Gh h) e).card:ℝ)≤Mread:=by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hCard0) (by norm_num)
  have hαRad:3*(Kroute:ℝ)*α≤actualOldNativeUniformDeltaF432:=by
    have hh:3*(Kroute:ℝ)*α≤3*(Kroute:ℝ)*(α+2*β):=by nlinarith [mul_nonneg (show 0≤(Kroute:ℝ) by positivity) hβ]
    exact (hh.trans (le_of_lt hPass')).trans hF
  have hTaylor:=actualOldNativeAnnularRawSineDQTaylorFromActualDQ432 (hNM:=hNM) (T h)
    axialDecode member decode δF δQ Cn Us Vs aInput bInput hδQ e c gs ws Kroute α β Cd Mread
    hα hβ hCd (by positivity) hws hDir' hSmall' hPass' hPassQ' hδF hF hFB hLK
    hPLen hRLen hSigRead hWeak.2.2 (actualOldNativeAllChannelLiteralT0Member432 (hNM:=hNM) order h e)
    hCard R hRad hαRad hPrice
  rw [←actualOldNativeSignedInputInsertion432 Ubar h wloc] at hTaylor
  have hPriceFinal:=actualOldNativeCanonicalHeldNoiseSineTaylor432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
    Uheld h e c ES hsel hSupp _ hQ0.symm hQ1.symm hTaylor
  have hαScale:α≤Cα*v.t:=by
    unfold α Cα
    calc
      _≤6*(Ctc*v.t)*(2*(Dn:ℝ)+2):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTc (by norm_num)) (by positivity)
      _=_:=by ring
  have hScale:=actualOldNativeAnnularNoiseSineActualScale432 (Kroute:ℝ) v.t α (3*β) β
    Cα (6*W0) Cd (2*W0) Mread (by positivity) ht.le hα (by positivity) hβ
    (by unfold Cα;positivity) (by positivity) hCd (by positivity) (by positivity)
    hαScale (by unfold β;ring_nf <;> exact le_rfl) (by unfold β;exact le_rfl)
  exact hPriceFinal.trans ((mul_le_mul_of_nonneg_left hScale (Real.sqrt_nonneg _)).trans_eq (by unfold E0;ring))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLiteralT0AnnularNoiseTaylor432
