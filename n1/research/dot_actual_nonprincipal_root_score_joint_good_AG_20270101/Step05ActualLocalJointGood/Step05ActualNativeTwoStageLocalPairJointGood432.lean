import Step05ActualNativeTwoStageLocalPairSmooth432
import Step05ActualNativeNormalizedMeanCompactOrder432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualNativeWeakRootedModelCompactOrder432
import Step05ActualNativeTwoStageWeakGerm432
import Step05ActualNativeUniformIBorelLocalBranch432
import Step05ActualNativeActualSelectedDQTwoStageReceiver432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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

/-! Actual genuine distinct ambient local branches identify the
original physical raw selected predictor on the complete two-stage
germ, including actual bond success persistence from its same
quaternion mean and positive base margin. No fixed-I radius. -/
theorem rawTopNativeTwoStageLocalPairJointGood432(ψL ψR:Bank→Z)(U0:Config N.val)(e:Link M.val)(K:ℕ)
    (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ<1)(hBond0:rawBondOK432 G U0 a e)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hψL:ContDiffAt ℝ K ψL (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T e.1 U0))
    (hψR:ContDiffAt ℝ K ψR (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T (advance e.1 e.2) U0))
    (hNearL:∀ᶠ U' in 𝓝 U0,ψL (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T e.1 U')=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U' e.1∧rawSiteOK432 G U' e.1)
    (hNearR:∀ᶠ U' in 𝓝 U0,ψR (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T (advance e.1 e.2) U')=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U' (advance e.1 e.2)∧rawSiteOK432 G U' (advance e.1 e.2)):
    let Q:=rawTopNativeTwoStageLocalPairMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e
    let F:=rawTopNativeTwoStageLocalPairPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e
    (1-δQ)^2≤rawTopNativeActualMeanRadiusSq432 (Q 0)∧ContDiffAt ℝ K F 0∧
    (rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U0 a β hδQ.le e=ᶠ[𝓝 0] F)∧
    (∀ᶠ u in 𝓝 (0:A),rawSiteOK432 G (actualOldPhysicalInsertedField432 U0 u) e.1∧
      rawSiteOK432 G (actualOldPhysicalInsertedField432 U0 u) (advance e.1 e.2)∧rawBondOK432 G (actualOldPhysicalInsertedField432 U0 u) a e)∧
    (∀ᶠ p in 𝓝 (0:Y),rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) e.1∧
      rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) (advance e.1 e.2)∧
      rawBondOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) a e):=by
  intro Q F
  let V:=rawTopNativeTwoStageInsertedField432 U0
  have ht:Tendsto V (𝓝 (0:Y)) (𝓝 U0):=by
    have hh:Tendsto V (𝓝 (0:Y)) (𝓝 (V 0)):=(rawTopNativeTwoStageInsertedContinuous432 (N:=N) U0).continuousAt.tendsto
    simpa only [V,rawTopNativeTwoStageInsertedZero432] using hh
  have hL:∀ᶠ p in 𝓝 (0:Y),rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψL U0 e.1 p=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (V p) e.1∧rawSiteOK432 G (V p) e.1:=by
    filter_upwards [ht.eventually hNearL] with p hp
    rw [rawTopNativeTwoStageModelLogPhysical432]
    exact hp
  have hR:∀ᶠ p in 𝓝 (0:Y),rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψR U0 (advance e.1 e.2) p=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (V p) (advance e.1 e.2)∧rawSiteOK432 G (V p) (advance e.1 e.2):=by
    filter_upwards [ht.eventually hNearR] with p hp
    rw [rawTopNativeTwoStageModelLogPhysical432]
    exact hp
  have hMean:=rawTopNativeTwoStageLocalPairMeanSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e K hψL hψR
  have hMeanEq:∀ᶠ p in 𝓝 (0:Y),Q p=actualOldNativeRawQuaternionMatrixLinear432 (rawBondAverage432 G (V p) a e):=by
    filter_upwards [hL,hR] with p hL' hR'
    exact rawTopNativeTwoStageLocalPairMeanExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 p e a hL'.1 hR'.1 hL'.2 hR'.2 hδ hsmall
  have hMean0:=hMeanEq.self_of_nhds
  rw [show V 0=U0 from rawTopNativeTwoStageInsertedZero432 (N:=N) U0] at hMean0
  have hR0:rawTopNativeActualMeanRadiusSq432 (Q 0)=‖rawBondAverage432 G U0 a e‖^2:=by
    rw [hMean0]
    exact actualOldNativeRawQuaternionRadius432 _
  have hRad0:(1-δQ)^2≤rawTopNativeActualMeanRadiusSq432 (Q 0):=by
    rw [hR0]
    change 1-‖rawBondAverage432 G U0 a e‖<δQ at hBond0
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hQpos:0<rawTopNativeActualMeanRadiusSq432 (Q 0):=(sq_pos_of_pos (sub_pos.mpr hδQ)).trans_le hRad0
  have hQne:Q 0≠0:=by
    intro h
    rw [h] at hQpos
    simp [rawTopNativeActualMeanRadiusSq432] at hQpos
  have hSmooth:ContDiffAt ℝ K F 0:=by
    exact ((rawTopNativeActualNormalizedMeanSmoothNonzero432 (Q 0) hQne).of_le (by simp)).comp 0 hMean
  let cost:=fun p:Y=>1-Real.sqrt (rawTopNativeActualMeanRadiusSq432 (Q p))
  have hCost:ContinuousAt cost 0:=continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp
    (rawTopNativeActualMeanRadiusSmooth432.continuous.continuousAt.comp hMean.continuousAt))
  have hCost0:cost 0<δQ:=by unfold cost;rw [hR0,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)];exact hBond0
  have hBond:∀ᶠ p in 𝓝 (0:Y),rawBondOK432 G (V p) a e:=by
    filter_upwards [hCost.eventually_lt continuousAt_const hCost0,hMeanEq] with p hc hM
    unfold cost at hc
    rw [hM] at hc
    change 1-Real.sqrt ((Matrix.trace (star (actualOldNativeRawQuaternionMatrixLinear432 (rawBondAverage432 G (V p) a e))*
      actualOldNativeRawQuaternionMatrixLinear432 (rawBondAverage432 G (V p) a e))).re/2)<δQ at hc
    rw [actualOldNativeRawQuaternionRadius432,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at hc
    exact hc
  have hSame:rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U0 a β hδQ.le e=ᶠ[𝓝 0] F:=by
    filter_upwards [hL,hR,hBond] with p hL' hR' hb
    exact (rawTopNativeTwoStageLocalPairPredictorExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 p e a β hδQ.le hL'.1 hR'.1 hL'.2 hR'.2 hb hδ hsmall).symm
  have hGoodPair:∀ᶠ p in 𝓝 (0:Y),rawSiteOK432 G (V p) e.1∧rawSiteOK432 G (V p) (advance e.1 e.2)∧rawBondOK432 G (V p) a e:=by
    filter_upwards [hL,hR,hBond] with p hL' hR' hb
    exact ⟨hL'.2,hR'.2,hb⟩
  have hC:Tendsto (fun u:A=>(u,(0:A))) (𝓝 0) (𝓝 (0:Y)):=by
    change Tendsto (fun u:A=>(u,(0:A))) (𝓝 0) (𝓝 ((0:A),(0:A)))
    have h0:ContinuousAt (fun u:A=>(u,(0:A))) (0:A):=(continuous_id.prodMk continuous_const).continuousAt
    exact h0.tendsto
  have hGood:∀ᶠ u in 𝓝 (0:A),rawSiteOK432 G (actualOldPhysicalInsertedField432 U0 u) e.1∧
      rawSiteOK432 G (actualOldPhysicalInsertedField432 U0 u) (advance e.1 e.2)∧rawBondOK432 G (actualOldPhysicalInsertedField432 U0 u) a e:=by
    filter_upwards [hC.eventually hGoodPair] with u hu
    simpa [V,rawTopNativeTwoStageInsertedField432,actualOldPhysicalInsertedFieldZero432] using hu
  exact ⟨hRad0,hSmooth,hSame,hGood,hGoodPair⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageLocalPairJointGood432
