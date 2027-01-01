import ActualOldNativeCanonicalRawBareNoChart432
import ActualOldNativeSectorPartition432
import ActualOldNativePreChartExactSectorProduct432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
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
local instance b1OwnerHeldN34W942BareCoreNoChartPart : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreNoChartPart : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreNoChartPart : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreNoChartPart : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local notation "w"=>fun (_:H)=>(1/384:ℝ)
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "PrTy"=>ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val
local notation "LIK"=>ActualOldNativeReverseLikelihoodKey432 M.val
local notation "Xraw"=> (fun U:Config N.val=>registeredOrdinaryInput S step row v U Ubar V (rawPredictor432 G U a β hδQ) cut)
local notation "Draw"=> (fun U:Config N.val=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut U)
local notation "angleRaw"=> (fun U:Config N.val=>fun e:Link N.val=>angle (U e*(Ubar e)⁻¹))
local notation "preprofileRaw"=> (fun U:Config N.val=>actualOldNativeOwnerPreHaarProfileValue432 (Xraw U) χ rho δ Wth cchart Sf Sn covered
  (actualOldNativeFineBad432 U v.t) active (angleRaw U))
local notation "bare"=>actualOldNativeCanonicalRawBareSource432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
  steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport
local notation "prechart"=> (fun U:Config N.val=>actualOldNativeOwnerPreChartProfileValue432 (Xraw U) χ δ Wth Sf Sn covered (actualOldNativeFineBad432 U v.t))
local notation "sector"=> (fun U:Config N.val=>actualOldNativeOriginalSectorProduct432 S step row v U Ubar V (rawPredictor432 G U a β hδQ)
  cut Sf Sn χ (δ*v.t) (Wth*v.t))
local notation "noChart"=> (fun (sf:Finset (RegisteredFace N.val))(sn:Finset (RegisteredBond M.val))(U:Config N.val)(βc:ℂ)=>
  actualOldNativeCanonicalRawBareNoChart432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut sf sn χ δ Wth selectedK Xsupport U βc)
local notation "Psec"=> (fun (sf:Finset (RegisteredFace N.val))(sn:Finset (RegisteredBond M.val))(U:Config N.val)=>
  actualOldNativeOriginalSectorProduct432 S step row v U Ubar V (rawPredictor432 G U a β hδQ)
    cut sf sn χ (δ*v.t) (Wth*v.t))
/-- The original raw action, relative tag and input coverage factors
before selection of fine/noise seed decisions. No tree/active mask,
Gaussian, determinant or cutoff coordinate factor. -/
def actualOldNativeRawBeforeSectorChoice432(U:Config N.val)(βc:ℂ):ℂ:=
    Complex.exp (-βc*(actualOldNativeMandatoryRawAction432 (Draw U) w:ℂ))*
      (∏l:LIK,(actualOldNativeRawReverseLikelihoodKey432 G U a β l:ℂ))*
      (∏x:PS N.val,if covered x then (1:ℂ) else if actualOldNativeFineBad432 U v.t x then 0 else 1)

local notation "before"=>actualOldNativeRawBeforeSectorChoice432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
  steps row v cut selectedK Xsupport

theorem actualOldNativeCanonicalRawNoChartSectorFactor432(U:Config N.val)(βc:ℂ):
    noChart Sf Sn U βc=before U βc*(Psec Sf Sn U:ℂ):=by
  classical
  let E:ℂ:=Complex.exp (-βc*(actualOldNativeMandatoryRawAction432 (Draw U) w:ℂ))*
    (∏l:LIK,(actualOldNativeRawReverseLikelihoodKey432 G U a β l:ℂ))
  let F:ℂ:=∏x:PS N.val,if covered x then (1:ℂ) else if actualOldNativeFineBad432 U v.t x then 0 else 1
  let P:ℂ:=(Psec Sf Sn U:ℂ)
  let pf:ℂ:=∏l:PrTy,actualOldNativeOwnerPreChartProfileValue432 (Xraw U) χ δ Wth Sf Sn covered
    (actualOldNativeFineBad432 U v.t) l
  change E*pf=(E*F)*P
  have hp:pf=P*F:=actualOldNativePreChartExactSectorProduct432 S step row v U Ubar V (rawPredictor432 G U a β hδQ)
    cut χ δ Wth Sf Sn covered (actualOldNativeFineBad432 U v.t)
  rw [hp]
  ring

/-- Literal original sector partition BEFORE choosing sector-
dependent A/mean/window/frozen/active data. This is not a sum of
Gaussian probabilities across changing covariances. -/
theorem actualOldNativeCanonicalRawNoChartSectorPartition432(U:Config N.val)(βc:ℂ):
    (∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),noChart sf sn U βc)=before U βc:=by
  classical
  let E:ℂ:=before U βc
  let P:=fun sf sn=>actualOldNativeOriginalSectorProduct432 S step row v U Ubar V
    (rawPredictor432 G U a β hδQ) cut sf sn χ (δ*v.t) (Wth*v.t)
  have hp:(∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),P sf sn)=1:=
    actualOldNativeOriginalSectorPartition432 S step row v U Ubar V
      (rawPredictor432 G U a β hδQ) cut χ (δ*v.t) (Wth*v.t)
  have hpc:(∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),(P sf sn:ℂ))=1:=by
    exact_mod_cast hp
  calc
    _=∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),E*(P sf sn:ℂ):=by
      apply Finset.sum_congr rfl
      intro sf _
      apply Finset.sum_congr rfl
      intro sn _
      exact actualOldNativeCanonicalRawNoChartSectorFactor432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
        steps row v cut sf sn χ δ Wth selectedK Xsupport U βc
    _=E*(∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),(P sf sn:ℂ)):=by
      simp_rw [←Finset.mul_sum]
    _=E:=by rw [hpc,mul_one]

theorem actualOldNativeCanonicalRawNoChartSectorIntegral432(βc:ℂ)
    (hI:∀sf:Finset (RegisteredFace N.val),∀sn:Finset (RegisteredBond M.val),
      Integrable (fun U:Config N.val=>noChart sf sn U βc) (linkMeasure N.val)):
    (∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),
      ∫U:Config N.val,noChart sf sn U βc ∂linkMeasure N.val)=
    ∫U:Config N.val,before U βc ∂linkMeasure N.val:=by
  classical
  have hinner(sf:Finset (RegisteredFace N.val)):
      (∑sn:Finset (RegisteredBond M.val),∫U:Config N.val,noChart sf sn U βc ∂linkMeasure N.val)=
        ∫U:Config N.val,∑sn:Finset (RegisteredBond M.val),noChart sf sn U βc ∂linkMeasure N.val:=
    (integral_finsetSum Finset.univ (fun sn _=>hI sf sn)).symm
  simp_rw [hinner]
  rw [←integral_finsetSum Finset.univ (fun sf _=>integrable_finset_sum _ (fun sn _=>hI sf sn))]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun U=>
    actualOldNativeCanonicalRawNoChartSectorPartition432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
      steps row v cut χ δ Wth selectedK Xsupport U βc))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawNoChartSectorFactor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawNoChartSectorPartition432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawNoChartSectorIntegral432
