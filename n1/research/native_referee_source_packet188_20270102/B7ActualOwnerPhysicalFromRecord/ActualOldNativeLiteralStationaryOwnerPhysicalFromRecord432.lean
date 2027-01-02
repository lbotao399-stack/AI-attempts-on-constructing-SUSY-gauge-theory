import ActualOldNativeOwnerLiteralT0PhysicalStageFromActualTaylor432
import ActualOldNativeLiteralOwnerScalarPrices432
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
open XuGap.ActualAffectedNativeFineBound851 XuGap.ActualNativeOwnerFineCount851
open XuGap.ActualNativeOwnerRawReserve851 XuGap.ActualLocalOwnerRawSeed851 XuGap.ActualNativeReserveFromCarry851 XuGap.ActualOwnerFineFromCarry851 XuGap.ActualCompleteFineReserve851 XuGap.ActualFlagCoverFromBox851 XuGap.ActualNativeOwnerSeedCount851 XuGap.ActualOwnerMismatchDefectPrice851 XuGap.ActualOwnerLossPartition851
open XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualAffectedLossFromRows851 XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualAffectedNativeCoarseSource851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 5000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b7StationaryPhysicalStageN : NeZero N.val:=⟨N.ne_zero⟩
local instance b7StationaryPhysicalStageM : NeZero M.val:=⟨M.ne_zero⟩
local instance b7StationaryPhysicalStageMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}



local instance b7StationaryPhysicalStageNonemptyBond:Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance b7StationaryPhysicalStageNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:PS M.val→FrameOrder)(V:Config M.val)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "axialDecode"=>fun (_:PS M.val)(x:(ActualOldNativeT0AxialTag432 step.L step.J))=>x
local notation "member"=>fun (_:Link M.val)(x:(ActualOldNativeT0BondTag432 step.L step.J))=>x.val
local notation "decode"=>fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J
variable (δF δQ Cn:ℝ)(aInput:PS M.val→ActualOldNativeT0AxialTag432 step.L step.J)(bInput:Link M.val→ActualOldNativeT0BondTag432 step.L step.J)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar aInput bInput hδQ
variable (J0:ℕ)(κmin D0:ℝ)(steps:List ActualOrdinaryHistoryStep)(s bf bc Rsel:ℝ)
local notation "ell0"=>11*Real.log (step.L:ℝ)/(3*Real.pi^2)
local notation "vCurve"=>fun q:ℝ=>actualOldNativeLiteralStationaryRows432 step.L bf bc Rsel (Real.exp q-ell0)
local notation "rCurve"=>fun q:ℝ=>actualOldNativeLiteralStationaryRadius432 (Real.exp q-ell0)
local notation "tCurve"=>fun q:ℝ=>(vCurve q).t
variable (v:ActualPhysicalRowScalars)(r:ℝ)(cut:ℕ)(y:ℝ)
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
local notation "flag"=> (id:NativeSite M.val→NativeSite M.val)
variable (Bad:Finset (NativeSite M.val))
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
variable (tag:PS M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance b7StationaryPhysicalStageAct : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
variable (z:ActualOldOrdinaryActiveCol432 N M step.L sites0 r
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
local notation "current"=>actualOldNativeCanonicalHeldAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
local notation "mean"=>actualOldNativeCanonicalMeanAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "frozen"=>(Finset.univ:Finset (Link N.val)).filter fun e=>actualFrozenLink sites0 step.L r tree e=true
local notation "fsite"=>fun (e:Link N.val)=>nativeCenteredParent (m:=M.val) step.L e.1
local notation "sg"=> (actualOldNativeHaarGaussianConstant432 y:ℂ)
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
be a chosen fine seed in the same actual 20r inner component,
provided this same installed owner factor is nonzero. No global
sector nonzero or signed raw predictor recomputation. -/
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut Uheld


local notation "kk"=>fun K:ℕ=>4*(2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((step.L:ℝ)^2)⁻¹

local notation "Rbox"=>fun K:ℕ=>K+2
local notation "LfR"=>fun K:ℕ=>kk K*(6*(step.L:ℝ)^4*(2*((K+2:ℕ):ℝ)+1)^4)
local notation "LfC"=>fun K:ℕ=>18*kk K*(2*((K+2:ℕ):ℝ)+1)^4
local notation "Kflag"=>fun K:ℕ=>max 4 (max (4*(6*(2*(K+2)+1)^4)) (4*486))
local notation "BrowF"=>36*Kf*(step.L:ℝ)^2*Ggeo
local notation "BcolF"=>36*(Kf/(step.L:ℝ)^2)*Ggeo
local notation "BrowN"=>12*Kn*Ggeo
local notation "BcolN"=>36*Kn*Ggeo
local notation "Cc"=>2*Ccap
local notation "CF"=>fun K:ℕ=>Cc*(3*BcolF*(Real.sqrt (row).cdfine+Ecap)+(Real.sqrt (row).cdout+ECcap)*LfC K)+2*v.bc*LfC K
local notation "CN"=>Cc*(3*BcolN*Real.sqrt step.κ+(Real.sqrt (row).cdout+ECcap)*1458)+2*v.bc*1458
local notation "CA"=>fun (K:ℕ) (ρowner:ℝ)=>((row).cdout+3*Cc^2*Dcap+
  Cc*(6*BrowF*max (Real.sqrt (row).cdfine) Ecap+12*Wth*BrowN*Real.sqrt step.κ+
  6*max (Real.sqrt (row).cdout) ECcap*(LfR K+2*Wth*4))+2*v.bc*(LfR K+2*Wth*4))*(256*(1+(ρowner+4))^4)
open Filter Topology XuGap.ActualInnerUnionReserve851 XuGap.ActualOwnerEnergyExponential851 XuGap.ActualSelectedEnergyRoster851 XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualAnnularAffineReserve851 XuGap.ActualWeightedAnnularNative851 XuGap.ActualSeedOwnerCardinality851
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites0 r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites0 r tree
local notation "Kraw"=>(step.L+8*actualOldNativeT0Radius432 step.L step.J:ℕ)
local notation "VC"=>Ccap*v.tc
local notation "Ctrue"=>max (Real.sqrt (row).cdfine+actualOldNativeFineEllCap432 η Ke+36*Kf*Ggeo*Ccap*2/(step.L:ℝ)^2)
  (2*Wth*Real.sqrt step.κ+36*Kn*Ggeo*Ccap*2)
local notation "Ccard"=>max (6*(step.L:ℝ)^4*405^4) (256*203^4)
local notation "c0"=>fun K:ℕ=>actualOldNativeOwnerCountCoefficient432 (row).cdfine v.bf κmin (row).cdout δ Wth (Kflag K)/4
local notation "out"=>fun o=>outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o)

open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualAnnularAffineReserve851
local notation "P0"=>actualOldNativeT0Radius432 step.L step.J
local notation "Prect"=>actualOldNativeLiteralT0RectSide432 step
local notation "Kbox"=>actualOldNativeLiteralT0RectBox432 step
local notation "Dn"=>(2*(Kraw/step.L)+4:ℕ)
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "TagB"=>ActualOldNativeT0BondTag432 step.L step.J
local notation "Mread"=>3*((2*((Fintype.card (I×I×FrameOrder)+Fintype.card (I×FrameOrder))*Kraw)+Fintype.card TagB*step.L:ℕ):ℝ)
local notation "Eta0"=>actualOldHistUniformContourWidth432 J0 κmin row/2
local notation "W0"=>2*cchart+cfrozen
local notation "R0"=>3*(Fintype.card HistTwo:ℝ)*Ke*actualOldNativeLiftGeom432 Eta0
local notation "V0"=>(Fintype.card (HistTwo×Fin 3):ℝ)*(Ke*(8/Eta0)*actualOldNativeLiftGeom432 (Eta0/2))*2*W0
local notation "EF"=>max (Real.sqrt (row).cdfine*(96*(2*W0)^2)) (R0*(96*(2*W0)^2)+V0)
local notation "Cα"=>12*(2*(Dn:ℝ)+2)
local notation "EB"=>fun Cd:ℝ=>Real.sqrt step.κ*3*((875*(Kraw:ℝ)^2+38*Kraw)*Cα^2+
      (875*(Kraw:ℝ)^2+38*Kraw)*(Cα+4*W0)^2+
      5*(Kraw:ℝ)*((6*W0)^2+2*(6*W0)*Cα)+Mread*(2*W0)*Cd*Cα)
local notation "CE"=>fun Cd:ℝ=>max EF (EB Cd)

local notation "ρowner"=>(4/5:ℝ)*r
local notation "Tbig"=>Real.exp (-(49:ℝ)/100*s)
local notation "rt"=>actualOldNativeOriginalTailCut432 step.L r
local notation "Dball"=>actualOldNativeOriginalWeakBall432 step.L Kraw r
local notation "δweak"=>actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball+1) Kraw Tbig
local notation "E"=>actualOldNativeAnnularMismatchCap432 step row η Kf Kn Ke Kec Kraw r s
local notation "Bdef"=>actualOldNativeAnnularDefectCap432 step η Kf Kn Kc Kraw r s

noncomputable abbrev actualOldNativeLiteralStationaryOwnerPhysicalFromRecord432 :=
  fun (hVEq:v=vCurve s)(hrEq:r=rCurve s)(hCutEq:cut=actualOldNativeOriginalFineCut432 r)(hyEq:y=Real.exp s)
    (βc:ℂ)
    (hBadEq:Bad=actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)
    (hδ:0<δ)(hδsmall:2*δ≤1)(hW:0<Wth)(hχ:∀u,4≤u→χ u=0)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (hδQ0:0<δQ)(hδQ1:δQ<1)(hPeriod:1<M.val)(hCn:0≤Cn)
    (hAdm:ActualHistUniformAdmission432 J0 steps)(hJ0:1≤J0)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J0)(hKJ:J0≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J0 κmin D0≤(step.L:ℝ)^2)
    (hbc:0≤bc)(hSel:0<Rsel)(hσ:Rsel⁻¹≤η/2)
    (hχplateau:∀u,0≤u→u≤1→χ u=1)
    (hcdF:0<(row).cdfine)(hbf:0<bf)(hcdcPos:0<(row).cdout)
    (hbcCap:bc≤(row).cdout/8)
    (hη:0<η)(hKf:0≤Kf)(hKn:0≤Kn)(hKc:0≤Kc)(hKe:0≤Ke)(hKec:0≤Kec)
    (δc:ℝ)(hδc0:0<δc)(hδc:δc≤1)(hCnCap:Cn≤actualOldT0BoxCnCap432 step.J*(step.L:ℝ))
    (hL1:24*(36*Kf*Ggeo)*Ccap≤(step.L:ℝ)^2*(Real.sqrt (row).cdfine*δ))
    (hL2:12*(36*Kf*Ggeo)*Ccap*Real.sqrt (row).cdfine≤(step.L:ℝ)^2*bf)
    (hL3:24*(36*Kf*Ggeo)*Ccap*Ecap*(256*256*(max 1 Rsel)^4+1)≤(step.L:ℝ)^2*bf)
    (hWpre:24*(36*Kn*Ggeo)*Ccap≤Real.sqrt κmin*Wth)
    (hF0:0<δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hPF:2*(2*step.L+2*Kraw+2)+2<N.val)(hPC:2*(Dball+1)+2<M.val)
    (m C:ℝ)(hm:0<m)(hC:0≤C)
    (hFloorA:(fullSelectedGram Win A0-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hFloorF:(Aflat-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hDiffR:∀i,∑j,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hDiffC:∀j,∑i,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hχ01:∀u,0≤χ u∧χ u≤1)(hρ01:∀u,0≤rho u∧rho u≤1)
    (center ell:ℝ)(hell:0<ell)(hdel:12≤ell^30)(hcenter:3*y/4≤center)
    (hDisk:‖βc-(center:ℂ)‖≤3*y/ell^30)
    (hrStrong:200+12*((step.J+3:ℕ):ℝ)≤r)
    (hSupportCut:Classical.choose (actualOldNativeLiteralT0StageSupportBudget432 step)≤r)
    (hcchart:0<cchart)(hd:dchart≤1)(hfrozen:0<cfrozen)
    (hChart:actualOldNativeRelativeCopyConstant432 step.L Kraw (2*Wth)*v.t<dchart)
    (hscale:(Real.pi/2)*actualOldNativeRelativeCopyConstant432 step.L Kraw (2*Wth)≤cfrozen)
    (hFrozen:∀s:ℝ,0≤s→s≤1→χfrozen s=1)
    (hNoisePeriod:2*Dn+2<M.val)
    (hsmallT:3*(Kraw:ℝ)*(6*v.t*(2*((2*step.L+2*Kraw+2:ℕ):ℝ)+2))<1)
    (hpassT:3*(Kraw:ℝ)*(6*v.t*(2*((2*step.L+2*Kraw+2:ℕ):ℝ)+2))<δF)
    (hFB:δF≤actualOldNativeRawBorelUniformThreshold432)
    (R Cd:ℝ)(hCd:0≤Cd)
    (hPrice:∀k:Fin 3,actualOldNativeAnnularSameBorelDQPricePredicate432 (step:=step)
      (actualOldNativeT0Root432 step.L step.J) (actualOldNativeT0Member432 step.L step.J) Kraw k R Cd)
    (hRad:6*v.tc*(2*(Dn:ℝ)+2)≤R)
    (hSmallN:25*(Kraw:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*W0*v.t)<1)
    (hPassN:3*(Kraw:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*W0*v.t)<δF)
    (hPassQ:(25*(Kraw:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*W0*v.t))^2/2<δQ)
    (hDir:6*W0*v.t≤1) =>
  fun (hp:ActualOldNativeLiteralOwnerScalarPrices432 step J0 κmin D0 v r cut s δF δQ Cn δc δ Wth cchart cfrozen Cd) =>
      have hVbf:v.bf=bf:=by rw [hVEq]; rfl
      have hVbc:v.bc=bc:=by rw [hVEq]; rfl
      have hVsel:v.rsel=Rsel:=by rw [hVEq]; rfl
      have hr:1≤r:=by linarith [show 0≤((step.J+3:ℕ):ℝ) by positivity]
      have hR:((Kbox+2:ℕ):ℝ)≤r:=by linarith [hp.hρBox,hp.hρ]
      have hcutLe:(cut:ℝ)≤r:=by rw [hCutEq]; exact (Nat.floor_le (by show 0≤r/100000;positivity)).trans (by linarith)
      have hLr:1≤(step.L:ℝ):=by exact_mod_cast (by omega:1≤step.L)
      have hCut:(cut:ℝ)/(step.L:ℝ)≤r:=(div_le_self (by positivity) hLr).trans hcutLe
      have hcutStrong:(cut:ℝ)≤(step.L:ℝ)*r:=hcutLe.trans (by nlinarith [show 0≤r by linarith])
      have hc0:=hp.hc0
      have hrCurve:∀ᶠ q in atTop,0≤rCurve q∧rCurve q≤(2:ℝ)*q^2:=
        (actualOldNativeLiteralStationaryRadiusCurve432 step.L (by omega)).1.mono fun _ hv=>⟨by linarith [hv.1],hv.2.2⟩
      have htCurve:∀ᶠ q in atTop,(1:ℝ)*Real.exp (-q/2)*Real.exp ((Real.log q)^2)≤tCurve q:=
        (actualOldNativeLiteralStationaryStageEnvelope432 step.L (by omega) bf bc Rsel).mono fun _ hv=>by simpa using hv.2.1.ge
      fun (hStageCut:actualOldNativeCanonicalOwnerStageCutoff432 step.L rCurve tCurve 2 1
        (3*C/(2*m)) ((Fintype.card (ActualOldNativeT0AxialTag432 step.L step.J):ℝ)+
          Fintype.card (ActualOldNativeT0BondTag432 step.L step.J)) (c0 Kbox/2)
        (by norm_num) (by norm_num) (by positivity) (by positivity) (by linarith) hrCurve htCurve≤s) =>
        let hBase:=actualOldNativeOwnerLiteralT0PhysicalStageFromActualTaylor432 (hNM:=hNM) order V δF δQ Cn aInput bInput hδQ J0 κmin D0 steps v cut Sf Sn Bad sites0 tag r UF dchart cfrozen χfrozen y z χ rho δ Wth cchart selectedK Xsupport
          βc hBadEq hSites o hr hδ hp.ht hδsmall hW hχ hB hR hδQ0 hδQ1 hPeriod hCn hp.hSmallF
        let hBase1:=hBase hAdm hJ0 hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hp.hTc hp.hTcFit hp.hTcSmall hcdcPos.le (by rwa [hVbc]) (by rwa [hVsel]) (by rwa [hVsel])
        let hBase2:=hBase1 hCut ρowner Tbig δc hp.hρ0 hp.hρ hp.htT hp.hWT hp.hk hχplateau hcdF (by rwa [hVbf]) hcdcPos hp.hRatio hδc (by rwa [hVbc]) hp.hSelCut
          hL1 (by simpa only [hVbf] using hL2) (by simpa only [hVbf,hVsel] using hL3) hWpre hp.hρBox hp.hFlagSmall
        let hBase3:=hBase2 E Bdef hp.hE hp.hBdef rt Dball δweak hp.hδweak hp.hrf hp.hrc hF0.le hF
          hp.hsmall hp.hpassF hp.hpassQ hp.hBall hPF hPC hp.hSmallRaw hp.hPassRaw hp.hf hp.hn le_rfl hp.hEweak hp.hBweak
        have hWcap:0≤Wcap:=by unfold actualOldNativeLiftGeom432;positivity
        have hDelay(h:H):((row).cdout*v.tc^4/8+6*(carryCap (Xh h) Wcap*v.tc)*E+3*(carryCap (Xh h) Wcap*v.tc)^2*Bdef)*
            (256*(1+(2*r+2))^4)≤c0 Kbox*v.t^2:=by
          have hmax:carryCap (Xh h) Wcap≤Ccap:=by
            change max (Real.sqrt (row).cdout) Wcap≤Ccap
            exact max_le (le_add_of_nonneg_right hWcap) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
          have hpos:0≤carryCap (Xh h) Wcap*v.tc:=mul_nonneg (carryCapNonneg (Xh h) Wcap) hp.hTc
          have hvc:carryCap (Xh h) Wcap*v.tc≤VC:=mul_le_mul_of_nonneg_right hmax hp.hTc
          have hl:6*(carryCap (Xh h) Wcap*v.tc)*E≤6*VC*E:=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvc (by norm_num)) hp.hE
          have hq:3*(carryCap (Xh h) Wcap*v.tc)^2*Bdef≤3*VC^2*Bdef:=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hvc 2) (by norm_num)) hp.hBdef
          have hfactor:0≤(256:ℝ)*(1+(2*r+2))^4:=mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
          exact (mul_le_mul_of_nonneg_right (add_le_add (add_le_add (le_refl ((row).cdout*v.tc^4/8)) hl) hq) hfactor).trans hp.hDelay
        let hBase4:=hBase3 hp.hFine hp.hNoise hp.hLargeFine hp.hLargeNoise hDelay m C hm hC hFloorA hFloorF hDiffR hDiffC hχ01 hρ01
        let hBase5:=hBase4 s rCurve tCurve 2 1 (by norm_num) (by norm_num) hc0 hrCurve htCurve hrEq (congrArg ActualPhysicalRowScalars.t hVEq) hyEq hStageCut center ell hell hdel hcenter hDisk
        hBase5 hrStrong hcutStrong hSupportCut hcchart hd hfrozen hChart hscale hFrozen hNoisePeriod hsmallT hpassT hFB
          R Cd hCd hPrice hRad hSmallN hPassN hPassQ hDir hp.hEtay hp.hTruePos hp.hVC hp.hBudget
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryOwnerPhysicalFromRecord432
