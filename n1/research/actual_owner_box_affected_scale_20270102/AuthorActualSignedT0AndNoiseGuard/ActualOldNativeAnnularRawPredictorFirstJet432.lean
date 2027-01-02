import ActualOldNativeVectorLineDerivativePrice432
import Step05ActualNativeTwoStageWeakPredictorGerm432
import Step05ActualNativeActualPredictorExternalValueJet432
import ActualOldNativeSameDirectionInsertionAdd432
import ActualOldNativeScalarLineJetShift432
import Step05ActualNativeMat2StarCLM432
import Step05ActualNativeTwoStageWeakGerm432
import Step05ActualNativeTwoStageModelPredictorUniformOrder432
import Step05ActualNativeActualSelectedDQTwoStageReceiver432
import Step05ActualNativeActualRootedFromSameBorel432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualOriginalNormalizedMeanGeneric432
import Step05ActualNativeBasedPhysicalUniformReentry432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(y:Site M.val)
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "Y"=>A×A
local notation "Bank"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I


/-- The first derivative of the identical original successful raw
predictor germ, at the genuine copied base. This pays the first-jet
factor in the same off-flat noise Taylor error, not an independent
fitted linear predictor. Fixed physical stage; no volume factor. -/
theorem actualOldNativeAnnularRawPredictorFirstJet432
    (ψ:Bank→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(U0:Config N.val)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))(a:Site M.val→TagA)(b:Link M.val→TagB)(e:Link M.val)
    (hδQpos:0<δQ)(hδQsmall:δQ<1)
    (ε:ℝ)(hε:0≤ε)(hεδ:ε<δF)(hεu:ε≤actualOldNativeUniformDeltaF432)
    (hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hRad:∀bank:Bank,∀z:Z,‖bank-actualOldBasedFlatBank432‖≤ε→‖z‖≤3*actualOldNativeUniformLogBound432 ε→actualOldBasedFrameY432 bank z=0→ψ bank=z)
    (hBond:rawBondOK432 G U0 a e)
    (hNearL:∀ᶠ U' in 𝓝 U0,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift σ) i j o)≤ε)
    (hNearR:∀ᶠ U' in 𝓝 U0,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift σ) i j o)≤ε)
    (hcloseL:‖rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1) 0-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ 2)
    (hcloseR:‖rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)) 0-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ 2):
    let m:ℝ:=(1-δQ)^2
    let hm:0<m:=sq_pos_of_pos (sub_pos.mpr hδQsmall)
    let D:=2*rawTopNativeActualNormalizedCompactConst432 2 m hm*rawTopNativeWeakConnectorConst432 ψ h0 hψ 2*(1+P+step.L:ℝ)
    let g:=fun x:A=>fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U0 x) a b hδQsmall.le e)
    1≤D∧ContDiffAt ℝ 2 g 0∧‖fderiv ℝ g 0‖≤D:=by
  intro m hm D g
  let F:=rawTopNativeTwoStageModelPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 e
  have hJ:=rawTopNativeTwoStageWeakPredictorGerm432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    ψ h0 hψ 2 U0 P hLift a b e hδQpos hδQsmall hBond ε hε hεδ hεu hsmall hRad
    hNearL hNearR hcloseL hcloseR
  have hVal:=rawTopNativeActualPredictorExternalValueJet432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn U0 a b hδQsmall.le e (ContinuousLinearMap.id ℝ A) 1 le_rfl
    ContinuousLinearMap.norm_id_le F 2 hJ.2.1 hJ.2.2.2.1 D hJ.1 hJ.2.2.1
  refine ⟨hJ.1,hVal.1,?_⟩
  simpa only [g,ContinuousLinearMap.id_apply,norm_iteratedFDeriv_one,one_mul,pow_one] using hVal.2 1 (by decide)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRawPredictorFirstJet432
