import ActualOldNativeCanonicalRawBareCore432
import ActualOldNativeAllChannelRawActionBorel432
import ActualOldNativeRawProfilesBorel432
import ActualOldNativeRawReverseLikelihoodKeyLaw432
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
local instance b1OwnerHeldN34W942BareCoreThin4 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreThin4 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreThin4 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreThin4 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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

/-- Actual raw bare source measurability. All-H action and each true
profile are populated by physical Borel sources. Only exact fixed-tag
likelihood Borel is kept as the displayed remaining premise until
the independent actual eligibility/card source is compiled. -/
theorem actualOldNativeCanonicalRawBareBorel432
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hχ:Measurable χ)(hρ:Measurable rho)
    (hLik:∀l:LIK,Measurable (fun U:Config N.val=>actualOldNativeRawReverseLikelihoodKey432 G U a β l))
    (βc:ℂ):
    StronglyMeasurable (fun U:Config N.val=>bare U βc):=by
  apply Measurable.stronglyMeasurable
  unfold actualOldNativeCanonicalRawBareSource432
  have hQ:=actualOldNativeRawPredictorUniformBorel432 (hNM:=hNM) (T idH) axialDecode member decode
    δF δQ Cn a β hδQ hF hFsmall
  have hRaw:=actualOldNativeAllChannelRawActionBorel432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut hF hFsmall w
  apply Measurable.mul
  · apply Measurable.mul
    · exact Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hRaw))
    · exact Finset.measurable_prod _ (fun l _=>Complex.continuous_ofReal.measurable.comp (hLik l))
  · exact Finset.measurable_prod _ (fun l _=>actualOldNativeRawPreHaarProfileBorel432 S step row v Ubar V
      (fun U:Config N.val=>rawPredictor432 G U a β hδQ) cut covered active χ rho δ Wth cchart Sf Sn hQ hχ hρ l)
/-- Exact actual fixed-tag eligibility/cardinality/mean Borel source
populates the last remaining literal likelihood measurability. -/
theorem actualOldNativeCanonicalRawBareUniformBorel432
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hχ:Measurable χ)(hρ:Measurable rho)(βc:ℂ):
    StronglyMeasurable (fun U:Config N.val=>bare U βc):=by
  apply actualOldNativeCanonicalRawBareBorel432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport hF hFsmall hχ hρ _ βc
  intro l
  exact actualOldNativeRawReverseLikelihoodKeyBorel432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
    a β hF hFsmall l

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareBorel432

#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareUniformBorel432
