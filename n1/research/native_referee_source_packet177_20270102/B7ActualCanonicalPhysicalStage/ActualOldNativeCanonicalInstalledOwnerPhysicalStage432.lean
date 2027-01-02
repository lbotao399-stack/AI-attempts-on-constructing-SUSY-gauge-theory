import ActualOldNativeCanonicalInstalledOwnerAncillaryReserve432
import ActualOldNativeAncillaryStageAdmission432
import ActualOldNativeAncillaryBetaHalf432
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
open Filter Topology Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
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
local instance b7OwnerPhysicalStageN34_AncFinal : NeZero N.val:=⟨N.ne_zero⟩
local instance b7OwnerPhysicalStageM34_AncFinal : NeZero M.val:=⟨M.ne_zero⟩
local instance b7OwnerPhysicalStageMetric34_AncFinal : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b7OwnerPhysicalStageNonempty34_AncFinal : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance b7OwnerPhysicalStageAct34_AncFinal : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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





/-- One actual physical fixed-stage threshold, selected before the lattice
periods, from the historical r upper and t comparable lower. Constants
P/H/c are fixed physical prices. This is not a supplied scalar reserve. -/
noncomputable abbrev actualOldNativeCanonicalOwnerStageCutoff432
    (L:ℕ)(rCurve tCurve:ℝ→ℝ)(Cr ct P Hprice c:ℝ)
    (hCr:0≤Cr)(hct:0<ct)(hP:0≤P)(hH:0≤Hprice)(hc:0<c)
    (hrCurve:∀ᶠ q in atTop,0≤rCurve q ∧ rCurve q≤Cr*q^2)
    (htCurve:∀ᶠ q in atTop,ct*Real.exp (-q/2)*Real.exp ((Real.log q)^2)≤tCurve q):ℝ :=
  Classical.choose (Filter.eventually_atTop.1
    (actualOldNativeAncillaryStageAdmission432 L rCurve tCurve Cr ct P Hprice c
      hCr hct hP hH hc hrCurve htCurve))

/-- Same original actual canonical installed owner, now consuming both
strict original stage and complex disk sources. The eventual condition is
chosen only from the actual fixed r/t functions and fixed original prices;
physical periods and fields do not affect cutoff selection. hEnergy remains
the exact live original reserve argument of the strict installed owner theorem. -/
noncomputable abbrev actualOldNativeCanonicalInstalledOwnerPhysicalStage432 :=
  fun (βc:ℂ)(o:originalFullSeedComponent851 sites0 r)
    (hSites:sites0=generatedSeedSites Xbar step.L id Sf Sn Bad)
    (hr1:1≤r)(m C:ℝ)(hm:0<m)(hC:0≤C)
    (hA:(fullSelectedGram Win A0-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hF:(Aflat-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hr:∀i,∑j,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hc:∀j,∑i,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hχ:∀u,0≤χ u∧χ u≤1)(hρ:∀u,0≤rho u∧rho u≤1)
    (s:ℝ)(rCurve tCurve:ℝ→ℝ)(Cr ct c:ℝ)
    (hCr:0≤Cr)(hct:0<ct)(hcpos:0<c)
    (hrCurve:∀ᶠ q in atTop,0≤rCurve q ∧ rCurve q≤Cr*q^2)
    (htCurve:∀ᶠ q in atTop,ct*Real.exp (-q/2)*Real.exp ((Real.log q)^2)≤tCurve q)
    (hrEq:r=rCurve s)(htEq:v.t=tCurve s)(hyEq:y=Real.exp s)
    (hCut:actualOldNativeCanonicalOwnerStageCutoff432 step.L rCurve tCurve Cr ct
      (3*C/(2*m)) ((Fintype.card TagA:ℝ)+Fintype.card TagB) c
      hCr hct (by positivity) (by positivity) hcpos hrCurve htCurve≤s)
    (center ell:ℝ)(hell:0<ell)(hdel:12≤ell^30)(hcenter:3*y/4≤center)
    (hDisk:‖βc-(center:ℂ)‖≤3*y/ell^30) =>
  let Pcap:=3*C/(2*m)
  let Hcap:ℝ:=Fintype.card TagA+Fintype.card TagB
  let stageProof:=actualOldNativeAncillaryStageAdmission432 step.L rCurve tCurve Cr ct Pcap Hcap c
    hCr hct (by dsimp [Pcap];positivity) (by dsimp [Hcap];positivity) hcpos hrCurve htCurve
  let gx:ℝ:=(Real.sqrt y)⁻¹
  let x:=s/2
  let b:=⌈500*r⌉₊
  let Sval:=v.t/gx
  let B0:=2000*Cr+1
  have hStage:
      1≤y ∧ 1≤x ∧ 0<gx ∧ gx≤1 ∧ x=Real.log (1/gx) ∧
      500*r≤(b:ℝ) ∧ (b:ℝ)≤B0*x^2 ∧
      v.t=gx*Sval ∧ 20≤Real.log x ∧
      4*(actualOldNativeCanonicalOwnerGLinear432*(4*(step.L:ℝ)^4*4*(2*B0+1)^4)+
        Pcap*(4*(step.L:ℝ)^4*4*(2*B0+1)^4)+Hcap*(5*(4:ℝ)*(2*B0+1)^4))/(c*ct^2)≤x ∧
      ct*Real.exp ((Real.log x)^2/4)≤Sval := by
    have h0:=Classical.choose_spec (Filter.eventually_atTop.1 stageProof) s hCut
    dsimp only at h0
    rw [←hrEq,←htEq,←hyEq] at h0
    exact h0
  let ⟨hy,hx,hg,hg1,hxg,hb,hb0,ht,hlog,hSize,hS⟩:=hStage
  have hβ: (1/2:ℝ)≤βc.re*((Real.sqrt y)⁻¹)^2:=
    (actualOldNativeAncillaryBetaHalf432 βc y center ell (by linarith) hell hdel hcenter hDisk).2
  actualOldNativeCanonicalInstalledOwnerAncillaryReserve432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut Sf Sn Bad sites0 tag r UF dchart cfrozen χfrozen y z χ rho δ Wth cchart
    selectedK Xsupport βc o hSites hr1 hy m C hm hC hA hF hr hc hχ hρ
    ⌈500*r⌉₊ hb (s/2) (2000*Cr+1) (v.t/(Real.sqrt y)⁻¹) c ct
    hx (by positivity) hb0 hxg ht hβ hcpos hct hlog hSize hS
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalOwnerStageCutoff432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalInstalledOwnerPhysicalStage432
