import Step05ActualNativeTwoStageModelMeanUniformOrder432
import Step05ActualNativeNormalizedMeanCompactOrder432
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

def rawTopNativeActualNormalizedCompactConst432(K:ℕ)(m:ℝ)(hm:0<m):ℝ:=
  Classical.choose (rawTopNativeActualNormalizedMeanCompactOrder432 K m hm)

theorem rawTopNativeTwoStageModelPredictorUniformOrder432(ψ:Bank→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(K:ℕ)(m:ℝ)(hm:0<m)(U0:Config N.val)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))(e:Link M.val)(p:Y)(hp:‖p‖≤1)
    (hcloseL:‖rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1) p-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ K)
    (hcloseR:‖rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)) p-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ K)
    (hRad:m≤rawTopNativeActualMeanRadiusSq432 (rawTopNativeTwoStageModelMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 e p)):
    let F:=rawTopNativeTwoStageModelPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 e
    let D:=K.factorial*rawTopNativeActualNormalizedCompactConst432 K m hm*rawTopNativeWeakConnectorConst432 ψ h0 hψ K*(1+P+step.L:ℝ)
    1≤D∧ContDiffAt ℝ K F p∧∀ k : ℕ, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k F p‖≤D^k:=by
  intro F D
  let Q:=rawTopNativeTwoStageModelMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 e
  let E:=rawTopNativeWeakConnectorConst432 ψ h0 hψ K*(1+P+step.L:ℝ)
  let C:=rawTopNativeActualNormalizedCompactConst432 K m hm
  have hQ:=rawTopNativeTwoStageModelMeanUniformOrder432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ h0 hψ K U0 P hLift e p hp hcloseL hcloseR
  have hn:‖Q p‖≤1:=by simpa [norm_iteratedFDeriv_zero] using hQ.2.2 0 (Nat.zero_le K)
  obtain ⟨hC,hNorm⟩:=Classical.choose_spec (rawTopNativeActualNormalizedMeanCompactOrder432 K m hm)
  have hNormQ:=hNorm (Q p) hn hRad
  have hF:ContDiffAt ℝ K F p:=(hNormQ.1.of_le (by simp)).comp p hQ.2.1
  have hf:(1:ℝ)≤K.factorial:=by exact_mod_cast Nat.factorial_pos K
  have hDE:D=(K.factorial:ℝ)*C*E:=by unfold D C E;ring
  have hD:1≤D:=by
    rw [hDE]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf hC) hQ.1
  refine ⟨hD,hF,?_⟩
  intro k hk hkK
  have h:=rawTopNativeLocalBothCompositionPrice432 Q actualFirstProtectedNormalizedMean432 p k (hQ.2.1.of_le (by exact_mod_cast hkK))
    (hNormQ.1.of_le (by simp)) C E (fun j hj=>hNormQ.2 j (hj.trans hkK)) (fun j _ hj=>hQ.2.2 j (hj.trans hkK))
  have hkf:(k.factorial:ℝ)≤K.factorial:=by exact_mod_cast Nat.factorial_le hkK
  have hA:1≤(K.factorial:ℝ)*C:=one_le_mul_of_one_le_of_one_le hf hC
  have hC':1≤C:=hC
  have hE':1≤E:=hQ.1
  have hCn:0≤C:=by linarith
  have hEp:0≤E^k:=pow_nonneg (by linarith) _
  calc
    _≤k.factorial*C*E^k:=h
    _≤(K.factorial*C)*E^k:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkf hCn) hEp
    _≤(K.factorial*C)^k*E^k:=mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hA hk) hEp
    _=D^k:=by unfold D E C;rw [←mul_pow];congr 1;ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageModelPredictorUniformOrder432
