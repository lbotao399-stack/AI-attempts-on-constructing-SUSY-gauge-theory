import ActualOldNativeInstalledOwnerSourceChartSupport432
import ActualOldNativeCanonicalRawBareHeldProfile432
import ActualOldNativeInstalledOwnerSourceHaarRegroup432
import ActualOldNativeInstalledDetLocalLog432
import ActualOldNativeWindowDeterminantNumericalRole432
import ActualOldNativeHeldHaarRatioProductBinding432
import ActualOldNativeGaussianBareResidualDetCancellation432
import ActualOldNativeHaarGaussianConstant432
import ActualOldNativeCanonicalRawBareMarkedGaussianIntegral432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualChosenSeedSector851 XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeCurvatureChord851
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b1OwnerHeldN34W9447Chart : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W9447Chart : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W9447Chart : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W9447Chart : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
variable {Seed:Type}[Fintype Seed]
variable (sites0:Seed→Finset (NativeSite M.val))(tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance b1OwnerHeldAct34W9447Chart : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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


local instance b1OwnerSourceChartComplEq:DecidableEq (RegisteredComplement M.val):=Classical.decEq _
variable (βc:ℂ)
local notation "LIK"=>ActualOldNativeReverseLikelihoodKey432 M.val
local notation "PrTy"=>ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val
local notation "profile"=>actualOldNativeOwnerProfileValue432 X χ rho δ Wth cchart Sf Sn covered bad active rlink
local notation "preprofile"=>actualOldNativeOwnerPreHaarProfileValue432 X χ rho δ Wth cchart Sf Sn covered bad active rlink
local notation "likelihood"=>actualOldNativeRawReverseLikelihoodKey432 G Uheld a β
local notation "Xraw"=> (fun U:Config N.val=>registeredOrdinaryInput S step row v U Ubar V (rawPredictor432 G U a β hδQ) cut)
local notation "Draw"=> (fun U:Config N.val=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut U)
local notation "rawCurrent"=> (fun U:Config N.val=>fun h b=>(A0).f (h,b)+∑q:ActualOldOrdinaryNativeCol432 N,
    (A0).L (h,b) q*actualOldNativeRawActiveCoordinate432 N M step.L sites0 r tree Ubar U q)
local notation "angleRaw"=> (fun U:Config N.val=>fun e:Link N.val=>angle (U e*(Ubar e)⁻¹))
local notation "preprofileRaw"=> (fun U:Config N.val=>actualOldNativeOwnerPreHaarProfileValue432 (Xraw U) χ rho δ Wth cchart Sf Sn covered
  (actualOldNativeFineBad432 U v.t) active (angleRaw U))
local notation "prevalueRaw"=> (fun U:Config N.val=>XuGap.ActualGeneratedMandatorySplit851.physicalMandatoryValue (Draw U) w selected
  (rawCurrent U) mean (y:ℂ) detLog (actualOldNativeRawReverseLikelihoodKey432 G U a β) (preprofileRaw U))


local notation "Jact"=>NativeActiveLinkSlot432 N M step.L sites0 r tree
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M step.L sites0 r tree
local notation "ww"=>curryAct ((Win).mean A0+(Real.sqrt y)⁻¹•z)
local notation "bare"=>actualOldNativeCanonicalRawBareSource432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
  steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport
local notation "Gcur"=>fullSelectedGram Win A0
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) step.L r
local notation "FLoc"=>∑e:Link N.val,actualFirstPhysicalDeterminantNegativeLog432 Gcur Aflat O O (.localPair e)
local notation "FTotal"=>(FLoc+
    (∑i:ActualOldOrdinaryNativeCol432 N,∑'k:ℕ,∑x:ActualOldOrdinaryNativeCol432 N,∑p:Fin k→ActualOldOrdinaryNativeCol432 N,
      actualFirstPhysicalDeterminantNegativeLog432 Gcur Aflat O O (.windowTail false i x k p))+
    (∑i:ActualOldOrdinaryNativeCol432 N,∑'k:ℕ,∑x:ActualOldOrdinaryNativeCol432 N,∑p:Fin k→ActualOldOrdinaryNativeCol432 N,
      actualFirstPhysicalDeterminantNegativeLog432 Gcur Aflat O O (.windowTail true i x k p))+
    (∑'k:ℕ,∑i:ActualOldOrdinaryNativeCol432 N,∑p:Fin k→ActualOldOrdinaryNativeCol432 N,
      actualFirstPhysicalDeterminantNegativeLog432 Gcur Aflat O O (.covarianceTail i k p)))
local notation "nAct"=>(actualOldNativeActiveLinks432 N M step.L sites0 r tree).card
local notation "nFro"=>(actualOldNativeFrozenLinks432 N M step.L sites0 r tree).card
local notation "nNt"=>(actualOldNativeNonTreeLinks432 N tree).card
local notation "sgR"=>actualOldNativeHaarGaussianConstant432 y
local notation "part"=>sgR^nAct*Real.sqrt ((Win).cov A0).det
local notation "base"=>sgR^nNt*(Real.sqrt Aflat.det)⁻¹
local notation "qC"=>originalRealQuadratic944 ((Win).cov A0)⁻¹ z
local notation "dAff"=>actualOldNativeMandatoryAffineAction432 selected current-actualOldNativeMandatoryAffineAction432 selected mean
local notation "haarProd"=>∏e:Jact,(actualOldNativeOwnerHaarSincRatio432 (actualOldNativePauliRadius432 (ww e)):ℂ)
local notation "ownerTotal"=>actualOldNativeInstalledOwnerSourceTotal432 X step.L sites0 r tree fine noise coarse compl affine D w selected current mean
    βc sg covered bad χ rho δ Wth cchart Sf Sn rlink detLog likelihood
/-- Exact physical owner total as a function of the literal held
coordinates and same installed raw/frozen/profile/likelihood data. -/
def actualOldNativeCanonicalOwnerSourceTotal432:ℂ:=ownerTotal

theorem actualOldNativeCanonicalOwnerChartSupport432(hr:1≤r)
    (ha:0<cchart*v.t)(hsmall:2*(cchart*v.t)<Real.pi/2)(hχ:∀s:ℝ,4≤s→χ s=0)
    (hTotal:ownerTotal≠0):ww∈Set.univ.pi (fun _:Jact=>lieOpenBall):=by
  apply actualOldNativeHeldBroadChartHemisphere432 step hNM tag sites0 r A0 (Real.sqrt y)⁻¹ z χ (cchart*v.t) ha hsmall hχ
  intro e
  have h:=actualOldNativeInstalledOwnerSourceChartSupport432 X step.L sites0 r tree fine noise coarse compl affine D w selected current mean
    βc sg covered bad χ rho δ Wth cchart Sf Sn rlink detLog likelihood hNM hr hTotal e.val (Finset.mem_filter.mp e.property).2
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalOwnerChartSupport432
