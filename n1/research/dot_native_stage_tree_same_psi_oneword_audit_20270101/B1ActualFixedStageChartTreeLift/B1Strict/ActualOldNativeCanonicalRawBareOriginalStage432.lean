import ActualOldNativeCanonicalRawBareTreeLiftOriginal432
import ActualOldNativeBroadChartScaleChoice432
import ActualOldNativeOuterChartRho432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualChosenSeedSector851 XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeGroupedPathPrice851
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b1OwnerHeldN34W942BareCoreNoChartTreeOriginStage : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreNoChartTreeOriginStage : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreNoChartTreeOriginStage : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreNoChartTreeOriginStage : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)
local notation "sites0"=>generatedSeedSites Xbar step.L flag Sf Sn Bad
variable (tag:PS M.val→FrameOrder)(r:ℝ)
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
local notation "reduce"=> (fun U:Config N.val=>actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U)
local notation "noChart"=>actualOldNativeCanonicalRawBareNoChart432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
 steps row v cut Sf Sn χ δ Wth selectedK Xsupport

variable (K:ℕ)
local notation "Cchart"=>actualBroadChartC432 step.L K δ Wth
local notation "Rho"=>actualOldNativeOuterChartRho432 χ (Cchart*v.t)
local notation "Achart"=>2*max δ Wth*v.t
/-- Original actual pre-chart raw integral with the fixed-before-
coupling chart constant and explicit wider outer cutoff, chosen
once by the original χ. No arbitrary chart support or rho premise. -/
theorem actualOldNativeCanonicalRawBareOriginalStagePointwise432(U:Config N.val)(βc:ℂ)
    (hF:0<δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hδ:0<δ)(hW:0<Wth)(ht:0<v.t)
    (htsmall:v.t≤actualBroadChartT432 step.L K δ Wth δF)
    (hχ:∀z,4≤z→χ z=0)(hχone:∀z≤1,χ z=1)
    (hK:4*step.L≤K)(hL2:2≤step.L)(hPeriod:2*(2*step.L+2*K+2)+2<N.val)
    (hLift:∀u:I,(canonicalRoute ((T idH).lift u)).length≤K)
    (hPair:∀u j0 o,(actualOrderedLiftRoute o ((T idH).lift j0-(T idH).lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o ((T idH).lift u)).length≤K)
    (hFineRadius:((3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤10*r)
    (hNoiseRadius:(6:ℝ)≤10*r):
    actualOldNativeCanonicalRawBareTreeLift432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
      steps row v cut Sf Sn sites0 tag r χ Rho δ Wth Cchart selectedK Xsupport U βc=noChart U βc:=by
  obtain ⟨haF,haN,hAF,hAN,hSmall,hPass,ha,hChart,hSeam⟩:=
    actualOldNativeBroadChartScaleChoice432 step.L K δ Wth δF v.t hδ hW hF ht htsmall
  exact actualOldNativeCanonicalRawBareTreeLiftOriginal432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut Sf Sn flag Bad tag r χ Rho δ Wth Cchart selectedK Xsupport K Achart U βc hF.le hFsmall
    haF haN hAF hAN ha hχ hχone (fun s hs hb=>actualOldNativeOuterChartRhoOne432 χ (Cchart*v.t) ha hχone s hs hb)
    hK hL2 hPeriod hSmall hPass hLift hPair hRoot hFineRadius hNoiseRadius hChart

theorem actualOldNativeCanonicalRawBareOriginalStageIntegral432(βc:ℂ)
    (hF:0<δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hδ:0<δ)(hW:0<Wth)(ht:0<v.t)
    (htsmall:v.t≤actualBroadChartT432 step.L K δ Wth δF)
    (hχ:∀z,4≤z→χ z=0)(hχone:∀z≤1,χ z=1)
    (hK:4*step.L≤K)(hL2:2≤step.L)(hPeriod:2*(2*step.L+2*K+2)+2<N.val)
    (hLift:∀u:I,(canonicalRoute ((T idH).lift u)).length≤K)
    (hPair:∀u j0 o,(actualOrderedLiftRoute o ((T idH).lift j0-(T idH).lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o ((T idH).lift u)).length≤K)
    (hFineRadius:((3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤10*r)
    (hNoiseRadius:(6:ℝ)≤10*r):
    (∫U:Config N.val,noChart U βc ∂linkMeasure N.val)=
      ∫U:Config N.val,actualOldNativeCanonicalRawBareTreeLift432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
        steps row v cut Sf Sn sites0 tag r χ Rho δ Wth Cchart selectedK Xsupport U βc ∂linkMeasure N.val:=by
  obtain ⟨haF,haN,hAF,hAN,hSmall,hPass,ha,hChart,hSeam⟩:=
    actualOldNativeBroadChartScaleChoice432 step.L K δ Wth δF v.t hδ hW hF ht htsmall
  exact actualOldNativeCanonicalRawBareOriginalIntegral432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut Sf Sn flag Bad tag r χ Rho δ Wth Cchart selectedK Xsupport K Achart βc hF.le hFsmall
    haF haN hAF hAN ha hχ hχone (fun s hs hb=>actualOldNativeOuterChartRhoOne432 χ (Cchart*v.t) ha hχone s hs hb)
    hK hL2 hPeriod hSmall hPass hLift hPair hRoot hFineRadius hNoiseRadius hChart
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareOriginalStageIntegral432

#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareOriginalStagePointwise432
