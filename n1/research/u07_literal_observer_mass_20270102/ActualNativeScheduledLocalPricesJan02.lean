import ActualOldNativeOwnerScheduledAffectedPrice432
import ActualOldNativeScheduledAffectedRowCaps432
import ActualOldNativeScheduledPreScalar432
import OriginalActualPhysicalCarryPrice851

/-! Exact scheduled current original local physical price reentry.
Prefactor names follow the actual signed numerical source; no
arbitrary source/normalizer. Source-only, coimport pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851 XuGap.ActualNativeSelectorCut851 XuGap.ActualOwnerEnergyBinding851
open XuGap.ActualAffectedNativeFineBound851
open XuGap.ActualNativeOwnerRawReserve851 XuGap.ActualOwnerMismatchDefectPrice851 XuGap.ActualOwnerLossPartition851
open XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualAffectedLossFromRows851 XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualAffectedNativeCoarseSource851
open XuGap.ActualNativeReserveFromCarry851 XuGap.ActualPhysicalCarryPrice851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102AffectedJoint : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102AffectedJoint : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102AffectedJoint : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102AffectedJoint : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (J0:ℕ)(κmin D0:ℝ)(steps:List ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0
local notation "η"=>actualOldNativeScheduledFiveRate432 J0 step.J κmin D0
local notation "Kf"=>actualOldNativeScheduledMfCap432 J0 step.J κmin D0
local notation "Kn"=>actualOldNativeScheduledMnCap432 J0 step.J κmin D0
local notation "Kc"=>actualOldNativeScheduledNCap432 J0 step.J κmin D0
local notation "Ke"=>actualOldHistUniformEllCap432 J0 κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0)
local notation "Ggeo"=>actualOldNativeLiftGeom432 η
local notation "Hgeo"=>actualOldNativeLiftGeom432 (η/2)
local notation "Ecap"=>3*(Fintype.card HistTwo:ℝ)*Ke*Ggeo
local notation "ECcap"=>3*(Fintype.card HistTwo:ℝ)*Kec*Ggeo
local notation "Wcap"=>3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo
local notation "Ccap"=>Real.sqrt (row).cdout+Wcap
local notation "Dcap"=>1+Ggeo^2*(1296*Kf^2+432*Kn^2+1728*Kc^2)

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
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance rootSeedGeoActUnique20270102AffectedJoint : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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
variable (sg:ℂ)
local notation "DeTy"=>Link N.val
local notation "anchorsDe"=>actualOldNativeDetPhysicalAnchors432 (m:=M.val) step.L
local notation "Aflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a β hδQ steps row v cut tag r dchart cfrozen χfrozen
local notation "detLog"=>actualOldNativeInstalledDetLocalExponent432 (N:=N) (M:=M) step.L sites0 r tree A0 Aflat
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "bad"=>actualOldNativeFineBad432 Uheld v.t
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "rlink"=>actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites0 r A0 (Real.sqrt y)⁻¹ z

/-! The actual selected held owner factor, same literal seed sites
and signed physical face corner. A nearby strong original row must
be a chosen fine seed in the same actual 20r inner component,
provided this same installed owner factor is nonzero. No global
sector nonzero or signed raw predictor recomputation. -/
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Uheld


local notation "kk"=>fun K:ℕ=>4*(2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((step.L:ℝ)^2)⁻¹
theorem actualNativeScheduledLocalAffectedReentryJan02 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(A:ActualInnerComponent sites0 r)
    (hA:A∈actualInnerOwnersOfFull sites0 r o)(hr:1≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hχ:∀u,4≤u→χ u=0)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (p Kbox:ℕ)(eP:I≃ActualStationaryRectPoint432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=(T idH).lift i)
    (hp:0<p)(hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤Kbox*step.L)(hR:((Kbox+2:ℕ):ℝ)≤r)
    (hJ:0<step.J)(hδQ0:0<δQ)(hδQ1:δQ<1)(hm:1<M.val)(hCn:0≤Cn)
    (hMem:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T idH).member d)
    (hSmallF:96*(p:ℝ)^10*(2*(δ*v.t))<δF)
    (hAdm:ActualHistUniformAdmission432 J0 steps)(hJ0:1≤J0)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J0)(hKJ:J0≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J0 κmin D0≤(step.L:ℝ)^2)
    (hTc:0≤v.tc)(hTcFit:v.tc≤2*v.t)(hTcSmall:v.tc≤1)(hcdc:0≤(row).cdout)(hbc:0≤v.bc)
    (hSel:0<v.rsel)(hσ:v.rsel⁻¹≤η/2)
    (hCut:(cut:ℝ)/(step.L:ℝ)≤r)(ρ Tbig δc:ℝ)(hρ0:0≤ρ)(hρ:ρ≤r)(htT:v.t≤Tbig)(hWT:2*Wth*v.t≤Tbig)(hk:0≤kk Kbox)(h:H):
    let Af:=rawOwned (actualInnerMask sites0 r A) (fine h)
    let Ab:=rawOwned (actualInnerMask sites0 r A) (noise h)
    let Ac:=rawOwned (actualInnerMask sites0 r A) (coarse h)
    let Aff:Finset (RegisteredFace M.val):=by
      classical
      exact Ac.filter (fun q:RegisteredFace M.val=>¬actualOldNativeUnaffectedAnchor432 S step row v Uheld Ubar V Qheld cut
        (actualOldNativeAffineSignedSite432 h q.1) ρ Tbig)
    let Xh0:=Xh h
    let R:=Kbox+2
    let k:=kk Kbox
    let Lfr:=k*(6*(step.L:ℝ)^4*(2*(R:ℝ)+1)^4)
    let Lfc:=18*k*(2*(R:ℝ)+1)^4
    let BrowF:=36*Kf*(step.L:ℝ)^2*Ggeo
    let BcolF:=36*(Kf/(step.L:ℝ)^2)*Ggeo
    let BrowN:=12*Kn*Ggeo
    let BcolN:=36*Kn*Ggeo
    let Ccarry:=2*Ccap
    let Bf:=6*BrowF*max (Real.sqrt Xh0.cd) Ecap
    let Bn:=12*Wth*BrowN*Real.sqrt Xh0.κ
    let Bc:=6*max (Real.sqrt Xh0.cdc) ECcap*(Lfr+2*Wth*4)
    let Bbox:=Lfr+2*Wth*4
    let Ff:=3*BcolF*(Real.sqrt Xh0.cd+Ecap)
    let Nn:=3*BcolN*Real.sqrt Xh0.κ
    let Fc:=(Real.sqrt Xh0.cdc+ECcap)*Lfc
    let Nc:=(Real.sqrt Xh0.cdc+ECcap)*1458
    let Cf:=Ccarry*(Ff+Fc)+2*Xh0.bc*Lfc
    let Cnoise:=Ccarry*(Nn+Nc)+2*Xh0.bc*1458
    let Ca:=(Xh0.cdc+3*Ccarry^2*Dcap+Ccarry*(Bf+Bn+Bc)+2*Xh0.bc*Bbox)*
      (256*(1+(ρ+4))^4)
    (∑q∈Aff,(coarseLoss Xh0 δc q+|mismatchEnergy Xh0.eval q|+|defectEnergy Xh0.eval q|))≤
      Cf*fineLinear Xh0 Af+Cnoise*Xh0.t*(∑b∈veryNoise Xh0 Ab (2*Wth*Xh0.t),chord (Xh0.noiseGroup b))+
      Ca*Xh0.t^2*((veryFine Xh0 Af Tbig).card:ℝ)+Ca*Xh0.t^2*((veryNoise Xh0 Ab Tbig).card:ℝ):=by
  intro Af Ab Ac Aff Xh0 R k Lfr Lfc BrowF BcolF BrowN BcolN Ccarry Bf Bn Bc Bbox Ff Nn Fc Nc Cf Cnoise Ca
  have hh:=actualOldNativeOwnerScheduledAffectedPrice432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ J0 κmin D0 steps v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
    selectedK Xsupport βc hSites o A hA hr hδ ht hδsmall hW hχ hB p Kbox eP hLift hp hLarge hSize hR
    hJ hδQ0 hδQ1 hm hCn hMem hSmallF hAdm hJ0 hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock
    hTc hTcFit hTcSmall hcdc hbc hSel hσ hCut ρ Tbig δc hρ0 hρ htT hWT hk h
  dsimp only [Cf,Cnoise,Ca]
  convert hh using 1 <;> push_cast <;> ring

/-- Same original physical signed row at a current held field:
the exact input-to-coarse row orientation, weighted ell' row,
and the original before-L pre-scalar margin. Carry uses the
stronger original max, not the upper sum envelope. -/
theorem actualNativeScheduledLocalRowsPreJan02
    (hAdm:ActualHistUniformAdmission432 J0 steps)(hJ0:1≤J0)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J0)(hKJ:J0≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J0 κmin D0≤(step.L:ℝ)^2)
    (hδ:0<δ)(hcd:0<(row).cdfine)(hbf:0<v.bf)(hW0:0≤Wth)
    (hL1:24*(36*Kf*Ggeo)*Ccap≤(step.L:ℝ)^2*(Real.sqrt (row).cdfine*δ))
    (hL2:12*(36*Kf*Ggeo)*Ccap*Real.sqrt (row).cdfine≤(step.L:ℝ)^2*v.bf)
    (hL3:24*(36*Kf*Ggeo)*Ccap*Ecap*(256*256*(max 1 v.rsel)^4+1)≤(step.L:ℝ)^2*v.bf)
    (hW:24*(36*Kn*Ggeo)*Ccap≤Real.sqrt κmin*Wth)
    (hTc:0≤v.tc)(hSel:0<v.rsel)(hσ:v.rsel⁻¹≤η/2)(hWcap:0≤Wcap)(h:H):
    let Xh0:=Xh h
    let BF:=36*(Kf/(step.L:ℝ)^2)*Ggeo
    let BN:=36*Kn*Ggeo
    (∀p:FC (RegisteredFace N.val),∑q:CC (RegisteredFace M.val),|Xh0.M (.inl p) q|≤BF) ∧
    (∀p:BC (RegisteredBond M.val),∑q:CC (RegisteredFace M.val),|Xh0.M (.inr p) q|≤BN) ∧
    (∀p:RegisteredFace N.val,∀a:Fin 3,∑q:RegisteredFace N.val×Fin 3,|Xh0.ell (p,a) q|≤Ecap) ∧
    (∀q:RegisteredFace N.val×Fin 3,∑p:RegisteredFace N.val,|Xh0.ell p q|≤Ecap) ∧
    (∀p:RegisteredFace M.val,∀a:Fin 3,∑q:RegisteredFace M.val×Fin 3,|Xh0.ellc (p,a) q|*
      Real.exp (Xh0.dc p q.1/Xh0.rsel)≤Wcap) ∧
    (∀q:CC (RegisteredFace M.val),|carry Xh0.eval q|≤carryCap Xh0 Wcap*Xh0.tc) ∧
    24*BF*carryCap Xh0 Wcap≤Real.sqrt Xh0.cd*δ ∧
    12*BF*carryCap Xh0 Wcap*Real.sqrt Xh0.cd≤Xh0.bf ∧
    24*BF*carryCap Xh0 Wcap*Ecap*(nativeCountCap Xh0+1)≤Xh0.bf ∧
    24*BN*carryCap Xh0 Wcap≤Real.sqrt Xh0.κ*Wth:=by
  intro Xh0 BF BN
  obtain ⟨hMfR,hMfC,hMnR,hMnC,hEllR,hEllC,hEllcR,hEllcC,hEllcW,hCarry,hDefAll⟩:=
    actualOldNativeScheduledAffectedRowCaps432 J0 steps step κmin D0
      hAdm hJ0 hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hNM
      v (actualOldNativeAffineSignedField432 Uheld h) (actualOldNativeAffineSignedField432 Ubar h)
      (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Qheld h)
      cut hTc hSel hσ
  obtain ⟨hQd,hLin,hOmit,hN⟩:=actualOldNativeScheduledPreScalar432 J0 steps step κmin D0
    hAdm hJ0 hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hNM
    v (actualOldNativeAffineSignedField432 Uheld h) (actualOldNativeAffineSignedField432 Ubar h)
    (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Qheld h)
    cut δ Wth hδ hcd hbf hW0 hL1 hL2 hL3 hW
  exact ⟨hMfC,hMnC,hEllR,hEllC,hEllcW,
    fun q=>evalCarryAbs Xh0 hTc Wcap hWcap hEllcW q,hQd,hLin,hOmit,hN⟩

end
end Step17Source.Occupied.Marked
