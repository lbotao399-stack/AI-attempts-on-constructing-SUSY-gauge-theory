import ActualOldNativeOwnerAnnularUnaffectedAnchor432
import ActualOldNativeOwnerLiteralT0HeldWeakMismatchDefectBudget432
import ActualOldNativeLiteralT0OwnerWeakRouteBounds432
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
set_option maxHeartbeats 6000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102AnnularMismatch : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102AnnularMismatch : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102AnnularMismatch : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}



local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:PS M.val→FrameOrder)(V:Config M.val)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "axialDecode"=>fun (_:PS M.val) (x:(ActualOldNativeT0AxialTag432 step.L step.J))=>x
local notation "member"=>fun (_:Link M.val) (x:(ActualOldNativeT0BondTag432 step.L step.J))=>x.val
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
local notation "Kroute"=>step.L+8*actualOldNativeT0Radius432 step.L step.J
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
local instance rootSeedGeoActUnique20270102AnnularMismatch : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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
be a chosen fine seed and force the H200 point into the actual inner union,
provided this same installed owner factor is nonzero. No global
sector nonzero or signed raw predictor recomputation. -/
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut Uheld

/- Actual annular coarse weak mismatch and defect on the same literal
T0 canonical held owner, all 384 physical signed channels. The
nonzero actual installed hB pays the original physical unaffected
test on every annular coarse anchor; the real stage E/B budgets
therefore supply the original raw row hypotheses of owner energy. -/
include aInput bInput in
theorem actualOldNativeOwnerLiteralT0AnnularMismatchDefect432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hχ:∀u,4≤u→χ u=0)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (ρ Tbig:ℝ)(hρ:ρ≤2*r)(hTF:v.t≤Tbig)(hTN:2*Wth*v.t≤Tbig)
    (hA:ActualHistUniformAdmission432 J0 steps)(hJ:1≤J0)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J0)(hKJ:J0≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(hD:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀i:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J0 κmin D0≤(step.L:ℝ)^2)
    (rt Dball:ℕ)(δw:ℝ)(hδw:0≤δw)
    (hrf:step.L*rt≤cut)(hrc:rt≤cut/step.L)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hsmall:25*(Kroute:ℝ)*δw<1)(hpassF:3*(Kroute:ℝ)*δw<δF)(hpassQ:(25*(Kroute:ℝ)*δw)^2/2<δQ)
    (hBall:3*(cut/step.L)+4*(Kroute/step.L)+10≤Dball)
    (hPF:2*(2*step.L+2*Kroute+2)+2<N.val)(hPC:2*(Dball+1)+2<M.val)(hPeriod:1<M.val)
    (hSmall:3*(Kroute:ℝ)*actualOldNativeRawFineComparisonChordCap432 step Kroute Tbig<1)
    (hPass:3*(Kroute:ℝ)*actualOldNativeRawFineComparisonChordCap432 step Kroute Tbig<δF)
    (hf:((Dball+1+3+(2*step.L+2*Kroute+4)/step.L:ℕ):ℝ)≤ρ)
    (hn:((Dball+1+6:ℕ):ℝ)≤ρ)
    (hFinal:actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball+1) Kroute Tbig≤δw)
    (E Bdef:ℝ)
    (hE:3*(actualOldNativeMColDiffCap432 step.L (step.L*rt) rt η Kf Kn δw*
      actualOldNativeE1GlobalCap432 step row η Ke δw Kroute+
      actualOldNativeMColCap432 step.L η Kf Kn*
        (actualOldNativeE1FineLocalCap432 (row).cdfine η Ke δw (step.L*rt)+
          actualOldNativeE1NoiseLocalCap432 step.κ δw Kroute)+
      actualOldNativeE1FineLocalCap432 (row).cdout η Kec δw rt)≤E)
    (hBdef:9*(Ggeo*Hgeo*(5184*Kf^2+1728*Kn^2+6912*Kc^2)*(2/η+2)*δw*step.L+
      Ggeo*Hgeo*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Kc^2)*Real.exp (-(η/2)*(rt:ℝ)))≤Bdef):
    let out:=outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o)
    (∀h q,out (coarse h q)=true→∀i:Fin 2,∀c:Fin 3,
      |((Xh h).eval.Mᵀ *ᵥ eAll (Xh h).eval) (q,i,c)-(Xh h).eval.coarse (q,i,c)|≤E)∧
    (∀h q,out (coarse h q)=true→∀i:Fin 2,∀c:Fin 3,
      ∑p:CC (RegisteredFace M.val),|defectMatrix (Xh h).eval (q,i,c) p|≤Bdef):=by
  classical
  intro out
  obtain ⟨hLK,hK4,hLift,hPLen,hRLen⟩:=actualOldNativeLiteralT0OwnerWeakRouteBounds432 (hNM:=hNM) order
  have hA0:0≤Tbig:=ht.le.trans hTF
  have hBds(h:H):
      (∀q:RegisteredFace M.val,actualOldNativeUnaffectedAnchor432 S step row v Uheld Ubar V Qheld cut
        (actualOldNativeAffineSignedSite432 h q.1) ρ Tbig→∀i:Fin 2,∀c:Fin 3,
        |((Xh h).eval.Mᵀ *ᵥ eAll (Xh h).eval) (q,i,c)-(Xh h).eval.coarse (q,i,c)|≤E)∧
      (∀q:RegisteredFace M.val,actualOldNativeUnaffectedAnchor432 S step row v Uheld Ubar V Qheld cut
        (actualOldNativeAffineSignedSite432 h q.1) ρ Tbig→∀i:Fin 2,∀c:Fin 3,
        ∑p:CC (RegisteredFace M.val),|defectMatrix (Xh h).eval (q,i,c) p|≤Bdef):=by
    exact actualOldNativeOwnerLiteralT0HeldWeakMismatchDefectBudget432 (hNM:=hNM) order δF δQ Cn h
      J0 steps κmin D0 v V cut aInput bInput hδQ tag sites0 r A0 UF (Real.sqrt y)⁻¹ z hPeriod Dball
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock rt Kroute δw hδw
      hrf hrc hδF hF (by push_cast; exact hsmall) (by push_cast; exact hpassF) (by push_cast; exact hpassQ) hLK hBall hLift hPLen hRLen
      ρ Tbig hA0 hK4 hPF hPC (by push_cast; exact hSmall) (by push_cast; exact hPass) hf hn hFinal E Bdef hE hBdef
  have hu(h:H)(q:RegisteredFace M.val)(hq:out (coarse h q)=true):
      actualOldNativeUnaffectedAnchor432 S step row v Uheld Ubar V Qheld cut
        (actualOldNativeAffineSignedSite432 h q.1) ρ Tbig:=
    actualOldNativeOwnerAnnularUnaffectedAnchor432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      aInput bInput hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart selectedK Xsupport
      βc hSites o hr hδ ht hδsmall hW hχ hB (actualOldNativeAffineSignedSite432 h q.1) ρ Tbig hρ hTF hTN hq
  exact ⟨fun h q hq i c=>(hBds h).1 q (hu h q hq) i c,
    fun h q hq i c=>(hBds h).2 q (hu h q hq) i c⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLiteralT0AnnularMismatchDefect432
