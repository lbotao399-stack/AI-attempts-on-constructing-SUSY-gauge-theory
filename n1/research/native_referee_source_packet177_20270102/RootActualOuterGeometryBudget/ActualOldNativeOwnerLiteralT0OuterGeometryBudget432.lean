import ActualOldNativeOwnerLiteralT0AnnularMismatchDefect432
import ActualOldNativeOwnerAnnularTrueResidualPrice432
import ActualOldNativeAnnularFineGood432
import ActualOldNativeAnnularCoarseGoodSameSites432
import ActualOldNativeScheduledAffectedRowCaps432
import ActualOldNativeOwnerSignedOuterCardPrice432
import ActualOldNativeAnnularPhysicalLossFromBudget432
import ActualOldNativeOwnerFullEnergyFromRows432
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
open XuGap.ActualSeedOwnerCardinality851 XuGap.ActualOwnerEnergyBinding851 XuGap.ActualAnnularAffineReserve851 XuGap.ActualNativeOwnerRawReserve851 XuGap.ActualWeightedAnnularNative851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootOuterGeoNUnique20270102AnnularMismatch : NeZero N.val:=⟨N.ne_zero⟩
local instance rootOuterGeoMUnique20270102AnnularMismatch : NeZero M.val:=⟨M.ne_zero⟩
local instance rootOuterGeoMetricUnique20270102AnnularMismatch : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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
local instance rootOuterGeoActUnique20270102AnnularMismatch : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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

local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites0 r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites0 r tree
local notation "VC"=> (Real.sqrt (row).cdout+3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo)*v.tc
local notation "Ctrue"=>max (Real.sqrt (row).cdfine+actualOldNativeFineEllCap432 η Ke+
        (36*Kf*Ggeo*(Real.sqrt (row).cdout+3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo)*2)/(step.L:ℝ)^2)
      (2*Wth*Real.sqrt step.κ+36*Kn*Ggeo*(Real.sqrt (row).cdout+3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo)*2)
local notation "Ccard"=>max (6*(step.L:ℝ)^4*405^4) (256*203^4)

/- Direct same literal T0 owner annular raw rows, selected Taylor fill and the
already-proved physical local reserve, not independently fitted row estimates.
All physical stage admissions retained. -/
include aInput bInput in
theorem actualOldNativeOwnerLiteralT0OuterGeometryBudget432 (βc:ℂ)
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut)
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
    (E Bdef:ℝ)
    (hSel:0<v.rsel)(hσ:v.rsel⁻¹≤η/2)(hSelCut:v.rsel*Real.log (2/v.t)≤(step.L:ℝ)*(r-1))
    (htc:0≤v.tc)(htc2:v.tc≤2*v.t)(hReach:(cut:ℝ)/(step.L:ℝ)+1≤2*r)
    (hcd:0≤(row).cdfine)(hcdc:0≤(row).cdout)
    (c0 Acap Etay:ℝ)(hc0:0≤c0)(hβ:0≤βc.re)(hAcap:0≤Acap)(hEtay:0≤Etay)(hVC:0≤VC)
    (hBudget:actualOldNativeAnnularOwnerCountBudget432 Ccard r v.t v.tc Acap Etay VC E Bdef (row).cdout c0):
    let own:=outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o)
    (∀ h p,own (fine h p)=true → chord ((Xh h).fineGroup p)≤(Xh h).t ∧ (Xh h).eval.mask p=true) ∧
    (∀ h q,own (coarse h q)=true → chord ((Xh h).coarseGroup q)≤(Xh h).tc) ∧
    (∀ h (q:CC (RegisteredFace M.val)),|carry (Xh h).eval q|≤VC) ∧
    (∀ h,annularPhysicalLoss Xh own fine noise coarse Acap Etay VC E Bdef h≤c0*v.t^2*(nativeOwnerCount sites0 r o:ℝ)/4):=by
  classical
  intro own
  refine ⟨?_,?_,?_,?_⟩
  · intro h p hp
    exact actualOldNativeAnnularFineGood432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aInput bInput hδQ
      steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart selectedK Xsupport
      βc hSites o hr hδ ht hδsmall hχ hB hSel hSelCut h p hp
  · intro h q hq
    exact actualOldNativeAnnularCoarseGoodSameSites432 S step row v Ubar V Qbar cut Sf Sn Bad hBad sites0 hSites r hr o h q hq
  · intro h q
    have hp:=actualOldNativeScheduledAffectedRowCaps432 J0 steps step κmin D0 hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hNM v
      (actualOldNativeAffineSignedField432 Uheld h) (actualOldNativeAffineSignedField432 Ubar h)
      (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Qheld h) cut htc hSel hσ
    exact hp.2.2.2.2.2.2.2.2.2.1 q
  · have hCard(h:H):=actualOldNativeOwnerSignedOuterCardPrice432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      aInput bInput hδQ steps row v cut Sf Sn flag Bad sites0 r hSites o hr h
    exact actualOldNativeAnnularPhysicalLossFromBudget432 Xh own fine noise coarse Ccard r v.t v.tc (row).cdout c0 Acap Etay VC E Bdef
      (nativeOwnerCount sites0 r o:ℝ) (by positivity) (fun h=>rfl) (fun h=>rfl)
      (fun h=>(hCard h).2.1) (fun h=>(hCard h).2.2.1) (fun h=>(hCard h).2.2.2) hBudget
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLiteralT0OuterGeometryBudget432
