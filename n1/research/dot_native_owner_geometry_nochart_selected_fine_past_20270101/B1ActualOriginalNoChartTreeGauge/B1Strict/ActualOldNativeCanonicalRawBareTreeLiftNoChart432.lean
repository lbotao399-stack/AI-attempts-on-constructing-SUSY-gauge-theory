import ActualOldNativeCanonicalRawBareNoChart432
import ActualOldNativeCanonicalRawBareTreeLift432
import ActualOldNativeRawSectorTreeGauge432
import ActualOldNativeCanonicalRawNoChartTreeGauge432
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
local instance b1OwnerHeldN34W942BareCoreNoChartLiftOnly : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreNoChartLiftOnly : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreNoChartLiftOnly : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreNoChartLiftOnly : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local notation "reduce"=> (fun U:Config N.val=>actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U)
local notation "noChart"=>actualOldNativeCanonicalRawBareNoChart432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
 steps row v cut Sf Sn χ δ Wth selectedK Xsupport

/-- This pointwise equality inserts original broad and outer Haar
extension profiles only once on the actual tree quotient. Outside
the original sector both actual sources vanish; on it the original
chart estimate supplies the plateau, not a Gaussian support claim. -/
theorem actualOldNativeCanonicalRawBareTreeLiftNoChart432(U:Config N.val)(βc:ℂ)
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (ha:0<cchart*v.t)(hχ:∀z,4≤z→χ z=0)
    (hρ:∀s:ℝ,0≤s→s≤2*(cchart*v.t) → rho s=1)
    (hBroad:sector (reduce U)≠0→∀e:Link N.val,active e=true→
      smallProfile χ (cchart*v.t) (angle ((reduce U) e*(Ubar e)⁻¹))=1):
    actualOldNativeCanonicalRawBareTreeLift432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
      steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport U βc=noChart U βc:=by
  rw [actualOldNativeCanonicalRawBareTreeLiftEq432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport U βc hF hFsmall]
  rw [actualOldNativeCanonicalRawBareNoChartEq432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport (reduce U) βc ha hχ hρ hBroad]
  exact actualOldNativeCanonicalRawNoChartTreeGauge432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a β hδQ steps row v cut Sf Sn tag χ δ Wth selectedK Xsupport U βc hF hFsmall
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareTreeLiftNoChart432
