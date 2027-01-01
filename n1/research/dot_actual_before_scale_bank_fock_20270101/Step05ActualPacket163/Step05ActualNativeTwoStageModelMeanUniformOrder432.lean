import Step05ActualNativeTwoStageActualPredictorModel432
import Step05ActualNativeWeakConnectorModelCompactOrder432
import Step05ActualNativeWeightedConnectorMeanJet432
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

def rawTopNativeWeakConnectorRadius432(ψ:Bank→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(K:ℕ):ℝ:=
  Classical.choose (rawTopNativeWeakConnectorModelCompactOrder432 ψ h0 hψ K)

def rawTopNativeWeakConnectorConst432(ψ:Bank→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(K:ℕ):ℝ:=
  Classical.choose (Classical.choose_spec (rawTopNativeWeakConnectorModelCompactOrder432 ψ h0 hψ K))

theorem rawTopNativeTwoStageModelMeanUniformOrder432(ψ:Bank→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(K:ℕ)(U0:Config N.val)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))(e:Link M.val)(p:Y)(hp:‖p‖≤1)
    (hcloseL:‖rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1) p-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ K)
    (hcloseR:‖rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)) p-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ K):
    let F:=rawTopNativeTwoStageModelMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 e
    let D:=rawTopNativeWeakConnectorConst432 ψ h0 hψ K*(1+P+step.L:ℝ)
    1≤D∧ContDiffAt ℝ K F p∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k F p‖≤D^k:=by
  intro F D
  let r:=rawTopNativeWeakConnectorRadius432 ψ h0 hψ K
  let B:=rawTopNativeWeakConnectorConst432 ψ h0 hψ K
  obtain ⟨hr,hB,hConn⟩:=Classical.choose_spec (Classical.choose_spec (rawTopNativeWeakConnectorModelCompactOrder432 ψ h0 hψ K))
  have hD:1≤D:=by
    change 1≤B*(1+P+step.L:ℝ)
    have hb:1≤B:=hB
    have hp:0≤(P:ℝ)+step.L:=by positivity
    nlinarith [mul_nonneg (show 0≤B by linarith) hp]
  let f:=fun a:Y=>fun d:TagB=>rawTopNativeTwoStageModelConnector432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U0 e d a
  have hC(d:TagB):ContDiffAt ℝ K (fun a=>f a d) p∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (fun a=>f a d) p‖≤D^k:=by
    have h:=hConn N.val U0 (fineCenter step.L step.hL hNM e.1) (fineCenter step.L step.hL hNM (advance e.1 e.2))
      T.lift (T.order e.1) (T.order (advance e.1 e.2)) P hLift T.r0 ((G).sampleLeft e d) ((G).sampleRight e d)
      ((G).site e.1 ((G).sampleLeft e d)) (List.replicate (G).L (.inl e.2)) p hp hcloseL hcloseR
    refine ⟨h.1,?_⟩
    intro k hk
    have hh:=h.2 k hk
    rw [List.length_replicate] at hh
    have hEq:(G).L=step.L:=rfl
    rw [hEq] at hh
    have hConst:Classical.choose (Classical.choose_spec (rawTopNativeWeakConnectorModelCompactOrder432 ψ h0 hψ K))=rawTopNativeWeakConnectorConst432 ψ h0 hψ K:=rfl
    rw [hConst] at hh
    exact hh
  have he:F=(fun a:Y=>∑d:TagB,rawBondWeight432 G e d • f a d):=by
    funext a
    unfold F rawTopNativeTwoStageModelMean432 f
    simp [Complex.real_smul]
  rw [he]
  refine ⟨hD,?_,?_⟩
  · apply ContDiffAt.sum
    intro d _
    change ContDiffAt ℝ K ((fun _ : Y=>rawBondWeight432 G e d) • (fun a=>f a d)) p
    exact contDiffAt_const.smul (hC d).1
  · intro k hk
    exact rawTopNativeWeightedMeanJet432 (rawBondWeight432 G e) (rawBondWeightNonneg432 G e) (rawBondWeightUnit432 G e)
      f p k _ (by positivity) (fun d=>(hC d).1.of_le (by exact_mod_cast hk)) (fun d=>(hC d).2 k hk)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageModelMeanUniformOrder432
