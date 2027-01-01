import Step05ActualNativeTwoStageLocalPairGerm432
import Step05ActualNativeSparseNormalizedMeanJet432
import Step05ActualNativeCopiedFineMarkMixedPath432
import Step05ActualNativeActualSelectedDQSparseReceiver432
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
open XuGap.ActualReplicaPlaquette851
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "Y"=>ActualFrameInput M.val×ℝ
local notation "Bank"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I


/-! Same original sparse actual selected raw predictor model, normalized
by its true positive bond mean. Uniform normalizer constants chosen
on fixed Mat2 shell; before-I/L quantitative input is the true sparse
local complete connector mean, not a surrogate fit. -/
theorem rawTopNativeSparseLocalPairNormalizedJet432(K:ℕ)(hδQ:δQ<1)
    (V:Config M.val)(q:ActualOldDirectCol432 N)(e:Link M.val)
    (a:Site M.val→TagA)(β:Link M.val→TagB)(ψL ψR:Bank→Z)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    let U:=centeredReplica (n:=N.val) step.L V
    let b:=actualOldDirectFrameInput432 N q
    let Q:=rawTopNativeCopiedFineMarkPullback432 (m:=M.val) step.L b
    let Mean:=rawTopNativeTwoStageLocalPairMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U e∘Q
    let F:=rawTopNativeTwoStageLocalPairPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U e∘Q
    rawBondOK432 G U a e→
    ContDiffAt ℝ K ψL (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T e.1 U)→
    ContDiffAt ℝ K ψR (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T (advance e.1 e.2) U)→
    (∀ᶠ U' in 𝓝 U,ψL (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T e.1 U')=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U' e.1∧rawSiteOK432 G U' e.1)→
    (∀ᶠ U' in 𝓝 U,ψR (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T (advance e.1 e.2) U')=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U' (advance e.1 e.2)∧rawSiteOK432 G U' (advance e.1 e.2))→
    ∀D:ℝ,1≤D→ContDiffAt ℝ K Mean 0→
      (∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k Mean 0‖≤D^k)→
    let C:=Classical.choose (rawTopNativeSparseNormalizedMeanJet432 K ((1-δQ)^2) (sq_pos_of_pos (sub_pos.mpr hδQ)))
    1≤C∧ContDiffAt ℝ K F 0∧
      (∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k F 0‖≤(C*D)^k)∧
      ((rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ.le e∘Q)=ᶠ[𝓝 0] F)∧
      (∀ᶠ u in 𝓝 (0:ActualFrameInput M.val),rawSiteOK432 G (actualOldPhysicalInsertedField432 U (rawTopNativeCopiedExternalInput432 step.L u)) e.1∧
        rawSiteOK432 G (actualOldPhysicalInsertedField432 U (rawTopNativeCopiedExternalInput432 step.L u)) (advance e.1 e.2)∧
        rawBondOK432 G (actualOldPhysicalInsertedField432 U (rawTopNativeCopiedExternalInput432 step.L u)) a e):=by
  intro U b Q Mean F hBond hψL hψR hNearL hNearR D hD hMean hJet C
  have h:=rawTopNativeTwoStageLocalPairGerm432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U e K a β hδQ hBond hδ hsmall hψL hψR hNearL hNearR
  have hR:(1-δQ)^2≤rawTopNativeActualMeanRadiusSq432 (Mean 0):=by
    simpa only [Mean,Function.comp_apply,map_zero] using h.1
  obtain ⟨hC,hN⟩:=Classical.choose_spec (rawTopNativeSparseNormalizedMeanJet432 K ((1-δQ)^2) (sq_pos_of_pos (sub_pos.mpr hδQ)))
  have hPrice:=hN Y Mean 0 D hD hMean hJet hR
  have hT:Tendsto Q (𝓝 (0:Y)) (𝓝 0):=by
    have hh:Tendsto Q (𝓝 (0:Y)) (𝓝 (Q 0)):=Q.continuous.continuousAt.tendsto
    simpa only [map_zero] using hh
  have hSame:(rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ.le e∘Q)=ᶠ[𝓝 0] F:=h.2.2.1.comp_tendsto hT
  let P:=rawTopNativeCopiedExternalInput432 (n:=N.val) (m:=M.val) step.L
  have hP:Tendsto P (𝓝 (0:ActualFrameInput M.val)) (𝓝 0):=by
    have hh:Tendsto P (𝓝 (0:ActualFrameInput M.val)) (𝓝 (P 0)):=P.continuous.continuousAt.tendsto
    simpa only [map_zero] using hh
  refine ⟨hC,hPrice.1,?_,hSame,hP.eventually h.2.2.2⟩
  intro k hk
  by_cases h0:k=0
  · subst k
    rw [norm_iteratedFDeriv_zero,pow_zero,←hSame.self_of_nhds]
    unfold rawTopNativeActualTwoStageRawPredictor432
    exact (fund_norm_one _).le
  · exact hPrice.2 k (by omega) hk

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSparseLocalPairNormalizedJet432
