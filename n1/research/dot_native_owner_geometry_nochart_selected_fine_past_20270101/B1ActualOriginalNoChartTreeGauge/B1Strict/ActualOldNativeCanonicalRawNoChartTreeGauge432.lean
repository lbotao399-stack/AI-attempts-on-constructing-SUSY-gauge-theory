import ActualOldNativeCanonicalRawBareNoChart432
import ActualOldNativeAllChannelTreeRawActionGauge432
import ActualOldNativeRawSectorTreeGauge432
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
local instance b1OwnerHeldN34W942BareCoreNoChartOnlyTree : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreNoChartOnlyTree : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreNoChartOnlyTree : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreNoChartOnlyTree : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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

theorem actualOldNativeCanonicalRawNoChartTreeGauge432(U:Config N.val)(βc:ℂ)
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    noChart (reduce U) βc=noChart U βc:=by
  have hQ:=actualOldNativeRawLocalTreePredictorInvariant432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
    tag U a β hδQ hF hFsmall
  have hSec:sector (reduce U)=sector U:=by
    calc
      _=actualOldNativeOriginalSectorProduct432 S step row v (reduce U) Ubar V (rawPredictor432 G U a β hδQ)
        cut Sf Sn χ (δ*v.t) (Wth*v.t):=
        congrArg (fun Q:Config M.val=>actualOldNativeOriginalSectorProduct432 S step row v (reduce U) Ubar V Q
          cut Sf Sn χ (δ*v.t) (Wth*v.t)) hQ
      _=_:=actualOldNativeOriginalSectorFineGauge432 S step row v U Ubar V (rawPredictor432 G U a β hδQ)
        cut Sf Sn χ (δ*v.t) (Wth*v.t) (actualOldNativeRawLocalTreeGauge432 step hNM tag U)
  have hFlag:(∏x:PS N.val,if covered x then (1:ℂ) else if actualOldNativeFineBad432 (reduce U) v.t x then 0 else 1)=
      ∏x:PS N.val,if covered x then (1:ℂ) else if actualOldNativeFineBad432 U v.t x then 0 else 1:=by
    apply Finset.prod_congr rfl
    intro x _
    exact congrArg (fun z:Bool=>if covered x then (1:ℂ) else if z then 0 else 1)
      (actualOldNativeRawFineBadGauge432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U v.t x)
  have hAct:actualOldNativeMandatoryRawAction432 (Draw (reduce U)) w=
        actualOldNativeMandatoryRawAction432 (Draw U) w:=
    actualOldNativeAllChannelTreeRawActionGauge432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
      steps row v cut tag U hF hFsmall w
  have hLik:(∏l:LIK,(actualOldNativeRawReverseLikelihoodKey432 G (reduce U) a β l:ℂ))=
      ∏l:LIK,(actualOldNativeRawReverseLikelihoodKey432 G U a β l:ℂ):=
    Finset.prod_congr rfl (fun l _=>congrArg (fun z:ℝ=>(z:ℂ))
      (actualOldNativeRawReverseLikelihoodKeyGauge432 (hNM:=hNM) (T idH) axialDecode member decode
        δF δQ Cn a β (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U hδQ hF hFsmall l))
  have hPr:(∏l:PrTy,prechart (reduce U) l)=∏l:PrTy,prechart U l:=by
    calc
      _=(sector (reduce U):ℂ)*
        (∏x:PS N.val,if covered x then (1:ℂ) else if actualOldNativeFineBad432 (reduce U) v.t x then 0 else 1):=
        actualOldNativePreChartExactSectorProduct432 S step row v (reduce U) Ubar V (rawPredictor432 G (reduce U) a β hδQ)
          cut χ δ Wth Sf Sn covered (actualOldNativeFineBad432 (reduce U) v.t)
      _=(sector U:ℂ)*(∏x:PS N.val,if covered x then (1:ℂ) else if actualOldNativeFineBad432 U v.t x then 0 else 1):=
        congrArg₂ (·*·) (congrArg (fun z:ℝ=>(z:ℂ)) hSec) hFlag
      _=_:=(actualOldNativePreChartExactSectorProduct432 S step row v U Ubar V (rawPredictor432 G U a β hδQ)
        cut χ δ Wth Sf Sn covered (actualOldNativeFineBad432 U v.t)).symm
  unfold actualOldNativeCanonicalRawBareNoChart432
  rw [hAct,hLik,hPr]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawNoChartTreeGauge432
