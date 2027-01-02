import ActualOldNativeOwnerLiteralT0PhysicalStageFromRows432
import ActualOldNativeOwnerLiteralT0AllInnerValueReserve432
import ActualOldNativeOwnerLiteralT0OuterGeometryBudget432
import ActualOldNativeOwnerLiteralT0AnnularMismatchDefect432
import ActualOldNativeOwnerAnnularTrueResidualPrice432
import ActualOldNativeGenericFilledPrices432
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
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b7FullLiteralStageN : NeZero N.val:=⟨N.ne_zero⟩
local instance b7FullLiteralStageM : NeZero M.val:=⟨M.ne_zero⟩
local instance b7FullLiteralStageMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}



local instance b7FullLiteralStageNonemptyBond:Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance b7FullLiteralStageNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:PS M.val→FrameOrder)(V:Config M.val)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "axialDecode"=>fun (_:PS M.val)(x:(ActualOldNativeT0AxialTag432 step.L step.J))=>x
local notation "member"=>fun (_:Link M.val)(x:(ActualOldNativeT0BondTag432 step.L step.J))=>x.val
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
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance b7FullLiteralStageAct : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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

theorem actualOldNativeOwnerIfFilledPrices432(s:Bool)(F cur A E:ℝ)
    (hA:0≤A)(hE:0≤E)(hTrue:|F|≤A)(hErr:s=true→|F-cur/Real.sqrt (1/384:ℝ)|≤E):
    let aff:=if s then cur/Real.sqrt (1/384:ℝ) else F
    |F|≤A+E∧|aff|≤A+E∧|F-aff|≤E:=by
  intro aff
  have hh:=actualOldNativeGenericFilledPrices432 s F cur A E hA hE hTrue hErr
  have he:actualOldNativeGenericFilledCurrent432 s F cur/Real.sqrt (1/384:ℝ)=aff:=by
    unfold aff actualOldNativeGenericFilledCurrent432
    by_cases hs:s=true
    · simp only [hs,if_pos]
    · simp only [hs,if_neg]
      exact mul_div_cancel_left₀ _ (by positivity)
  rw [he] at hh
  exact hh

noncomputable abbrev actualOldNativeOwnerLiteralT0PhysicalStageFromActualPrices432 :=
  fun (βc:ℂ)
    (hBadEq:Bad=actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:1≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hχ:∀u,4≤u→χ u=0)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (p Kbox:ℕ)(eP:(ActualOldNativeT0Label432 step.L step.J)≃ActualStationaryRectPoint432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=(T idH).lift i)
    (hp:0<p)(hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤Kbox*step.L)(hR:((Kbox+2:ℕ):ℝ)≤r)
    (hJ:0<step.J)(hδQ0:0<δQ)(hδQ1:δQ<1)(hPeriod:1<M.val)(hCn:0≤Cn)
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
    (hCut:(cut:ℝ)/(step.L:ℝ)≤r)(ρ Tbig δc:ℝ)(hρ0:0≤ρ)(hρ:ρ≤r)(htT:v.t≤Tbig)(hWT:2*Wth*v.t≤Tbig)(hk:0≤kk Kbox)
    (hχplateau:∀u,0≤u→u≤1→χ u=1)
    (hcdF:0<(row).cdfine)(hbf:0<v.bf)(hcdcPos:0<(row).cdout)
    (hRatio:(1/2:ℝ)≤v.tc/v.t)(hδc:δc≤1)(hbcCap:v.bc≤(row).cdout/8)
    (hSelCut:v.rsel*Real.log (2/v.t)≤(step.L:ℝ)*(r-1))
    (hL1:24*(36*Kf*Ggeo)*Ccap≤(step.L:ℝ)^2*(Real.sqrt (row).cdfine*δ))
    (hL2:12*(36*Kf*Ggeo)*Ccap*Real.sqrt (row).cdfine≤(step.L:ℝ)^2*v.bf)
    (hL3:24*(36*Kf*Ggeo)*Ccap*Ecap*(256*256*(max 1 v.rsel)^4+1)≤(step.L:ℝ)^2*v.bf)
    (hWpre:24*(36*Kn*Ggeo)*Ccap≤Real.sqrt κmin*Wth)
    (hρBox:((Kbox+2:ℕ):ℝ)+4≤ρ)
    (hFlagSmall:Tbig*(kk Kbox*(6*(step.L:ℝ)^4*(2*((Kbox+2:ℕ):ℝ)+1)^4)+4)≤δc)
    (E Bdef:ℝ)(hE:0≤E)(hBdef:0≤Bdef)
    (rt Dball:ℕ)(δweak:ℝ)(hδweak:0≤δweak)
    (hrf:step.L*rt≤cut)(hrc:rt≤cut/step.L)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hsmall:25*(Kraw:ℝ)*δweak<1)(hpassF:3*(Kraw:ℝ)*δweak<δF)(hpassQ:(25*(Kraw:ℝ)*δweak)^2/2<δQ)
    (hLK:step.L≤Kraw)(hBall:3*(cut/step.L)+4*(Kraw/step.L)+10≤Dball)
    (hLiftRaw:∀i:(ActualOldNativeT0Label432 step.L step.J),(canonicalRoute ((actualOldNativeLiteralT0432 step.L step.J hNM order 0).lift i)).length≤Kraw)
    (hPLen:∀i j o,(actualOrderedLiftRoute o ((actualOldNativeLiteralT0432 step.L step.J hNM order 0).lift j-
      (actualOldNativeLiteralT0432 step.L step.J hNM order 0).lift i)).length≤Kraw)
    (hRLen:∀i o,(actualOrderedLiftRoute o ((actualOldNativeLiteralT0432 step.L step.J hNM order 0).lift i)).length≤Kraw)
    (hK4:4*step.L≤Kraw)(hPF:2*(2*step.L+2*Kraw+2)+2<N.val)(hPC:2*(Dball+1)+2<M.val)
    (hSmallRaw:3*(Kraw:ℝ)*actualOldNativeRawFineComparisonChordCap432 step Kraw Tbig<1)
    (hPassRaw:3*(Kraw:ℝ)*actualOldNativeRawFineComparisonChordCap432 step Kraw Tbig<δF)
    (hf:((Dball+1+3+(2*step.L+2*Kraw+4)/step.L:ℕ):ℝ)≤ρ)
    (hn:((Dball+1+6:ℕ):ℝ)≤ρ)
    (hFinal:actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball+1) Kraw Tbig≤δweak)
    (hEweak:3*(actualOldNativeMColDiffCap432 step.L (step.L*rt) rt η Kf Kn δweak*
      actualOldNativeE1GlobalCap432 step row η Ke δweak Kraw+
      actualOldNativeMColCap432 step.L η Kf Kn*
        (actualOldNativeE1FineLocalCap432 (row).cdfine η Ke δweak (step.L*rt)+
          actualOldNativeE1NoiseLocalCap432 step.κ δweak Kraw)+
      actualOldNativeE1FineLocalCap432 (row).cdout η Kec δweak rt)≤E)
    (hBweak:9*(Ggeo*Hgeo*(5184*Kf^2+1728*Kn^2+6912*Kc^2)*(2/η+2)*δweak*step.L+
      Ggeo*Hgeo*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Kc^2)*Real.exp (-(η/2)*(rt:ℝ)))≤Bdef)
    (hFine:CF Kbox≤v.bf/16)(hNoise:CN/(2*Wth)≤step.κ/16)
    (hLargeFine:CA Kbox ρ*v.t≤(v.bf/16)*Tbig)
    (hLargeNoise:CA Kbox ρ*v.t^2≤(step.κ/16)*Tbig^2)
    (hDelay:∀h:H,((row).cdout*v.tc^4/8+6*(carryCap (Xh h) Wcap*v.tc)*E+3*(carryCap (Xh h) Wcap*v.tc)^2*Bdef)*
      (256*(1+(2*r+2))^4)≤actualOldNativeOwnerCountCoefficient432 (row).cdfine v.bf κmin (row).cdout δ Wth (Kflag Kbox)/4*v.t^2 )
    (m C:ℝ)(hm:0<m)(hC:0≤C)
    (hFloorA:(fullSelectedGram Win A0-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hFloorF:(Aflat-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hDiffR:∀i,∑j,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hDiffC:∀j,∑i,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hχ01:∀u,0≤χ u∧χ u≤1)(hρ01:∀u,0≤rho u∧rho u≤1)
    (s:ℝ)(rCurve tCurve:ℝ→ℝ)(Cr ct:ℝ)
    (hCr:0≤Cr)(hct:0<ct)(hc0:0<c0 Kbox)
    (hrCurve:∀ᶠ q in atTop,0≤rCurve q∧rCurve q≤Cr*q^2)
    (htCurve:∀ᶠ q in atTop,ct*Real.exp (-q/2)*Real.exp ((Real.log q)^2)≤tCurve q)
    (hrEq:r=rCurve s)(htEq:v.t=tCurve s)(hyEq:y=Real.exp s)
    (hStageCut:actualOldNativeCanonicalOwnerStageCutoff432 step.L rCurve tCurve Cr ct
      (3*C/(2*m)) ((Fintype.card (ActualOldNativeT0AxialTag432 step.L step.J):ℝ)+
        Fintype.card (ActualOldNativeT0BondTag432 step.L step.J)) (c0 Kbox/2)
      hCr hct (by positivity) (by positivity) (by linarith) hrCurve htCurve≤s)
    (center ell:ℝ)(hell:0<ell)(hdel:12≤ell^30)(hcenter:3*y/4≤center)
    (hDisk:‖βc-(center:ℂ)‖≤3*y/ell^30)
    (hrStrong:200+12*((step.J+3:ℕ):ℝ)≤r)(hcutStrong:(cut:ℝ)≤(step.L:ℝ)*r)
    (Etay:ℝ)(hEtay:0≤Etay)(hTruePos:0≤Ctrue*v.t)(hVC:0≤VC)
    (hBudget:actualOldNativeAnnularOwnerCountBudget432 Ccard r v.t v.tc (Ctrue*v.t+Etay) Etay VC E Bdef (row).cdout (c0 Kbox))
    (hFEsel:∀h p,out o (fine h p)=true→∀i c,sf h p=true→|trueFineResidual (Xh h) p i c-current h (.inl (p,i,c))/Real.sqrt (1/384:ℝ)|≤Etay)
    (hBEsel:∀h p,out o (noise h p)=true→∀c,sb h p=true→|trueNoiseResidual (Xh h) p c-current h (.inr (p,c))/Real.sqrt (1/384:ℝ)|≤Etay) =>
  have hr0:0≤r:=by linarith
  have hy:0<y:=by rw [hyEq];positivity
  have hβ0:0≤βc.re:= (actualOldNativeAncillaryBetaHalf432 βc y center ell hy hell hdel hcenter hDisk).1
  have hρ₂:ρ≤2*r:=by linarith
  have hReach:(cut:ℝ)/(step.L:ℝ)+1≤2*r:=by linarith
  let hLocal:=actualOldNativeOwnerLiteralT0AllInnerValueReserve432 (hNM:=hNM) order V δF δQ Cn aInput bInput hδQ J0 κmin D0 steps v cut Sf Sn Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart selectedK Xsupport
    βc hBadEq hSites o hr hδ ht hδsmall hW hχ hB
    p Kbox eP hLift hp hLarge hSize hR hJ hδQ0 hδQ1 hPeriod hCn hMem hSmallF
    hAdm hJ0 hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hTc hTcFit hTcSmall hcdc hbc hSel hσ
    hCut ρ Tbig δc hρ0 hρ htT hWT hk hχplateau hcdF hbf hcdcPos hRatio hδc hbcCap hSelCut
    hL1 hL2 hL3 hWpre hρBox hFlagSmall E Bdef hE hBdef rt Kraw Dball δweak hδweak hrf hrc hδF hF
    hsmall hpassF hpassQ hLK hBall hLiftRaw hPLen hRLen hK4 hPF hPC hSmallRaw hPassRaw hf hn hFinal hEweak hBweak
    hFine hNoise hLargeFine hLargeNoise hDelay
  let hOuter:=actualOldNativeOwnerLiteralT0OuterGeometryBudget432 (hNM:=hNM) order V δF δQ Cn aInput bInput hδQ J0 κmin D0 steps v cut Sf Sn Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart selectedK Xsupport
    βc hBadEq hSites o hr0 hδ ht hδsmall hW hχ hB ρ Tbig hρ₂ htT hWT
    hAdm hJ0 hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock E Bdef hSel hσ hSelCut hTc hTcFit hReach
    hcdF.le hcdc (c0 Kbox) (Ctrue*v.t+Etay) Etay hc0.le hβ0 (add_nonneg hTruePos hEtay) hEtay hVC hBudget
  let hBds:=actualOldNativeOwnerLiteralT0AnnularMismatchDefect432 (hNM:=hNM) order V δF δQ Cn aInput bInput hδQ J0 κmin D0 steps v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart selectedK Xsupport
    βc hSites o hr0 hδ ht hδsmall hW hχ hB ρ Tbig hρ₂ htT hWT hAdm hJ0 hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock
    rt Dball δweak hδweak hrf hrc hδF hF
    (by push_cast at hsmall; exact hsmall) (by push_cast at hpassF; exact hpassF) (by push_cast at hpassQ; exact hpassQ)
    hBall hPF hPC hPeriod (by push_cast at hSmallRaw; exact hSmallRaw) (by push_cast at hPassRaw; exact hPassRaw) hf hn hFinal E Bdef hEweak hBweak
  let hTrue:=actualOldNativeOwnerAnnularTrueResidualPrice432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aInput bInput hδQ
    J0 steps κmin D0 v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart selectedK Xsupport
    βc hSites o hr0 hδ ht hδsmall hW hχ hB hAdm hJ0 hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hTc hSel hσ hTcFit hReach
  let hFinePrices:=fun h p hp i c=>actualOldNativeOwnerIfFilledPrices432 (sf h p) (trueFineResidual (Xh h) p i c) (current h (.inl (p,i,c)))
    (Ctrue*v.t) Etay hTruePos hEtay (hTrue.1 h p hp i c) (hFEsel h p hp i c)
  let hNoisePrices:=fun h p hp c=>actualOldNativeOwnerIfFilledPrices432 (sb h p) (trueNoiseResidual (Xh h) p c) (current h (.inr (p,c)))
    (Ctrue*v.t) Etay hTruePos hEtay (hTrue.2 h p hp c) (hBEsel h p hp c)
  actualOldNativeOwnerLiteralT0PhysicalStageFromRows432 (hNM:=hNM) order V δF δQ Cn aInput bInput hδQ J0 κmin D0 steps v cut Sf Sn Bad sites0 tag r UF dchart cfrozen χfrozen y z χ rho δ Wth cchart selectedK Xsupport
    βc o hSites hrStrong hcutStrong m C hm hC hFloorA hFloorF hDiffR hDiffC hχ01 hρ01
    s rCurve tCurve Cr ct (c0 Kbox) hCr hct hc0 hrCurve htCurve hrEq htEq hyEq hStageCut center ell hell hdel hcenter hDisk
    (Ctrue*v.t+Etay) Etay VC E Bdef hLocal (add_nonneg hTruePos hEtay) hEtay hVC (fun h=>hcdF.le)
    (fun h=>le_trans hmin.le hκs) (fun h=>hcdc) hOuter.1
    (fun h p hp i c=>(hFinePrices h p hp i c).1)
    (fun h p hp i c=>(hFinePrices h p hp i c).2.1)
    (fun h p hp i c=>(hFinePrices h p hp i c).2.2)
    (fun h p hp c=>(hNoisePrices h p hp c).1)
    (fun h p hp c=>(hNoisePrices h p hp c).2.1)
    (fun h p hp c=>(hNoisePrices h p hp c).2.2)
    hOuter.2.1 hOuter.2.2.1 hBds.1 hBds.2 hOuter.2.2.2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLiteralT0PhysicalStageFromActualPrices432

#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerIfFilledPrices432
