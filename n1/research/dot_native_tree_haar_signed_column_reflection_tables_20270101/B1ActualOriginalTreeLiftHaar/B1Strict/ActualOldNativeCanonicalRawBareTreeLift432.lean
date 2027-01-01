import ActualOldNativeCanonicalRawBareCore432
import ActualOldNativeAllChannelTreeRawActionGauge432
import ActualOldNativeRawReverseLikelihoodKeyLaw432
import ActualOldNativeRawLocalTreeGaugeIntegral432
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
local instance b1OwnerHeldN34W942BareCoreThin6 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreThin6 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreThin6 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreThin6 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local notation "reduce"=> (fun U:Config N.val=>actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U)
/-- Original all-channel compact action and fixed tag weights read on
the RAW configuration before removing the true local forest. The
coordinate profile is explicitly the original profile of the
gauge-reduced physical field (not an assumed gauge invariant raw
angle). This is the chart-controlled bare source; no determinant,
frozen normalization, affine ratio or Jacobian yet. -/
def actualOldNativeCanonicalRawBareTreeLift432(U:Config N.val)(βc:ℂ):ℂ:=
  Complex.exp (-βc*(actualOldNativeMandatoryRawAction432 (Draw U) w:ℂ))*
    (∏l:LIK,(actualOldNativeRawReverseLikelihoodKey432 G U a β l:ℂ))*
    (∏l:PrTy,preprofileRaw (reduce U) l)

theorem actualOldNativeCanonicalRawBareTreeLiftEq432(U:Config N.val)(βc:ℂ)
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeUniformDeltaF432):
    actualOldNativeCanonicalRawBareTreeLift432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
      steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport U βc=bare (reduce U) βc:=by
  unfold actualOldNativeCanonicalRawBareTreeLift432 actualOldNativeCanonicalRawBareSource432
  rw [←actualOldNativeAllChannelTreeRawActionGauge432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut tag U hF hFsmall w]
  simp_rw [actualOldNativeRawReverseLikelihoodKeyGauge432 (hNM:=hNM) (T idH) axialDecode member decode
    δF δQ Cn a β (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U hδQ hF hFsmall]

local notation "Jfree"=>RawLocalFreeEdge432 step hNM tag
local instance b1BareTreeLiftFinW9453:Fintype Jfree:=Fintype.ofFinite _
theorem actualOldNativeCanonicalBareFillFreeBorel432:Measurable (actualOldRawLocalFillFree432 step hNM tag):=by
  apply measurable_pi_lambda
  intro e
  by_cases h:¬tree e=true
  · simpa [actualOldRawLocalFillFree432,h] using measurable_pi_apply (⟨e,h⟩:Jfree)
  · simp [actualOldRawLocalFillFree432,h]

theorem actualOldNativeCanonicalRawBareTreeLiftIntegral432(βc:ℂ)
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeUniformDeltaF432)
    (hMeas:StronglyMeasurable (fun U=>bare U βc)):
    (∫U,actualOldNativeCanonicalRawBareTreeLift432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
      steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport U βc∂linkMeasure N.val)=
      ∫U:Jfree→SU2,bare (actualOldRawLocalFillFree432 step hNM tag U) βc∂actualOldRawLocalFreeMeasure432 step hNM tag:=by
  have hm:=actualOldRawLocalGaugeFreeMeasure432 step hNM tag
  have hstrong:StronglyMeasurable (fun U:Jfree→SU2=>bare (actualOldRawLocalFillFree432 step hNM tag U) βc):=
    hMeas.comp_measurable (actualOldNativeCanonicalBareFillFreeBorel432 (step:=step) (hNM:=hNM) tag)
  have hmap:=integral_map (μ:=linkMeasure N.val) hm.measurable.aemeasurable
    (f:=fun U:Jfree→SU2=>bare (actualOldRawLocalFillFree432 step hNM tag U) βc) hstrong.aestronglyMeasurable
  rw [hm.map_eq] at hmap
  rw [hmap]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [actualOldRawLocalGaugeCoordinatesReduced432 step hNM tag]
  exact actualOldNativeCanonicalRawBareTreeLiftEq432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport U βc hF hFsmall
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareTreeLiftEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareTreeLiftIntegral432
