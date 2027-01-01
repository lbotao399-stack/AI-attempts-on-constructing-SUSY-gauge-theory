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

theorem rawTopNativeTwoStageWeakPredictorJointGood432(ψ:Bank→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(K:ℕ)(U0:Config N.val)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))(a:Site M.val→TagA)(b:Link M.val→TagB)(e:Link M.val)
    (hδQpos:0<δQ)(hδQsmall:δQ<1)(hBond0:rawBondOK432 G U0 a e)
    (ε:ℝ)(hε:0≤ε)(hεδ:ε<δF)(hεu:ε≤actualOldNativeUniformDeltaF432)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hRad:∀bank:Bank,∀z:Z,‖bank-actualOldBasedFlatBank432‖≤ε→‖z‖≤3*actualOldNativeUniformLogBound432 ε→actualOldBasedFrameY432 bank z=0→ψ bank=z)
    (hNearL:∀ᶠ U' in 𝓝 U0,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift σ) i j o)≤ε)
    (hNearR:∀ᶠ U' in 𝓝 U0,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift σ) i j o)≤ε)
    (hcloseL:‖rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1) 0-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ K)
    (hcloseR:‖rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)) 0-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ K):
    ∀ᶠ p in 𝓝 (0:Y),rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) e.1∧
      rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) (advance e.1 e.2)∧
      rawBondOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) a e:=by
  let V:=rawTopNativeTwoStageInsertedField432 U0
  let Q:=rawTopNativeTwoStageModelMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 e
  have hδ:0≤δF:=hε.trans hεδ.le
  have hL:=rawTopNativeTwoStageWeakGerm432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 e.1 ε hε hεδ hεu hsmall hRad hNearL
  have hR:=rawTopNativeTwoStageWeakGerm432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 (advance e.1 e.2) ε hε hεδ hεu hsmall hRad hNearR
  have hMean:=rawTopNativeTwoStageModelMeanUniformOrder432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ h0 hψ K U0 P hLift e 0 (by simp) hcloseL hcloseR
  have hMeanEq:∀ᶠ p in 𝓝 (0:Y),Q p=actualOldNativeRawQuaternionMatrixLinear432 (rawBondAverage432 G (V p) a e):=by
    filter_upwards [hL,hR] with p hL' hR'
    exact rawTopNativeTwoStageModelMeanExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 p e a hL'.1 hR'.1 hL'.2 hR'.2 hδ hsmall
  have hMean0:=hMeanEq.self_of_nhds
  rw [show V 0=U0 from rawTopNativeTwoStageInsertedZero432 (N:=N) U0] at hMean0
  have hR0:rawTopNativeActualMeanRadiusSq432 (Q 0)=‖rawBondAverage432 G U0 a e‖^2:=by
    rw [hMean0]
    exact actualOldNativeRawQuaternionRadius432 _
  let cost:=fun p:Y=>1-Real.sqrt (rawTopNativeActualMeanRadiusSq432 (Q p))
  have hCost:ContinuousAt cost 0:=continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp
    (rawTopNativeActualMeanRadiusSmooth432.continuous.continuousAt.comp hMean.2.1.continuousAt))
  have hCost0:cost 0<δQ:=by
    unfold cost
    rw [hR0,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact hBond0
  have hBond:∀ᶠ p in 𝓝 (0:Y),rawBondOK432 G (V p) a e:=by
    filter_upwards [hCost.eventually_lt continuousAt_const hCost0,hMeanEq] with p hc hM
    unfold cost at hc
    rw [hM] at hc
    change 1-Real.sqrt ((Matrix.trace (star (actualOldNativeRawQuaternionMatrixLinear432 (rawBondAverage432 G (V p) a e))*
      actualOldNativeRawQuaternionMatrixLinear432 (rawBondAverage432 G (V p) a e))).re/2)<δQ at hc
    rw [actualOldNativeRawQuaternionRadius432,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at hc
    exact hc
  have hGoodPair:∀ᶠ p in 𝓝 (0:Y),rawSiteOK432 G (V p) e.1∧rawSiteOK432 G (V p) (advance e.1 e.2)∧rawBondOK432 G (V p) a e:=by
    filter_upwards [hL,hR,hBond] with p hL' hR' hb
    exact ⟨hL'.2,hR'.2,hb⟩
  exact hGoodPair

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageWeakPredictorJointGood432
