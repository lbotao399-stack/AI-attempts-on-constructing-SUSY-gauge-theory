import Step05ActualNativeActualSelectedDQTwoStageReceiver432
import Step05ActualNativeLocalLinearJetNormAt432
import Step05ActualNativeLocalOccurrencePullback432

/-! Exact same actual raw predictor first-stage value, with independent
inner stage set to literal zero. External physical CLM P may be the
original copied coarse insertion (or a frozen gauge rotation).
Actual model germ and model jets yield value C^K and jet price;
no direct DQ or right-trivial derivative needed for eAll noise value.
-/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix Matrix.Norms.L2Operator ContDiff Topology BigOperators
open Filter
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
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "A"=>ActualFrameInput N.val
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]

theorem rawTopNativeActualPredictorExternalValueJet432(U:Config N.val)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)
    (P:E→L[ℝ]A)(C:ℝ)(hC:1≤C)(hP:‖P‖≤C)(F:A×A→Mat2)(K:ℕ)
    (hF:ContDiffAt ℝ K F 0)
    (hSame:rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ e=ᶠ[𝓝 0] F)
    (D:ℝ)(hD:1≤D)(hJet:∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j F 0‖≤D^j):
    let f:=fun u:E=>fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U (P u)) a β hδQ e)
    ContDiffAt ℝ K f 0∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k f 0‖≤(C*D)^k:=by
  intro f
  let Q:E→L[ℝ](A×A):=P.prod 0
  have hQ:‖Q‖≤C:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro u
    change max ‖P u‖ ‖(0:A)‖≤C*‖u‖
    simp only [norm_zero,max_eq_left (norm_nonneg _)]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have hT:Tendsto Q (𝓝 (0:E)) (𝓝 (0:A×A)):=by
    have hQ0:ContinuousAt Q (0:E):=Q.continuous.continuousAt
    simpa only [map_zero] using hQ0.tendsto
  have he:f=ᶠ[𝓝 0] (F∘Q):=by
    filter_upwards [hT.eventually hSame] with u hu
    simpa [f,Q,rawTopNativeActualTwoStageRawPredictor432,actualOldPhysicalInsertedFieldZero432] using hu
  have hFQ:ContDiffAt ℝ K (F∘Q) 0:=by
    have h:=hF
    rw [←map_zero Q] at h
    exact h.comp 0 Q.contDiff.contDiffAt
  refine ⟨hFQ.congr_of_eventuallyEq he,?_⟩
  intro k hk
  rw [(he.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds]
  rw [rawTopNativeLocalLinearJetPullback432 Q F k (hF.of_le (by exact_mod_cast hk))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_mul (hJet k hk) (pow_le_pow_left₀ (norm_nonneg _) hQ _) (by positivity) (by positivity)).trans_eq (by rw [←mul_pow,mul_comm])

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPredictorExternalValueJet432
