import Step05ActualNativeSparseLocalPairMeanUniform432
import ActualPaperNativeSimpleRetainedCount432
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

theorem rawTopNativeCanonicalSparsePairMeanUniform432(K:ℕ):
    let r:=rawTopNativeSparseLocalPairRadius432 K
    let C:=rawTopNativeSparseLocalPairMeanCap432 K
    0<r∧1≤C∧∀(V:Config M.val)(q:ActualOldDirectCol432 N)(e:Link M.val)
      (ψL ψR:Bank→Z),
      let P:=16*(step.J+3)+15
      let U:=centeredReplica (n:=N.val) step.L V
      let b:=actualOldDirectFrameInput432 N q
      let Q:=rawTopNativeCopiedFineMarkPullback432 (m:=M.val) step.L b
      let FL:=rawTopNativeTwoStageActualBasedBank432 U (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1)∘Q
      let FR:=rawTopNativeTwoStageActualBasedBank432 U (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2))∘Q
      (∀i j,|T.lift i j|≤((step.J+3)*step.L:ℕ))→2*((step.J+3)*step.L)≤N.val→
      ‖FL 0-actualOldBasedFlatBank432‖<r→‖FR 0-actualOldBasedFlatBank432‖<r→‖ψL (FL 0)‖<r→‖ψR (FR 0)‖<r→
      ContDiffAt ℝ K ψL (FL 0)→ContDiffAt ℝ K ψR (FR 0)→
      (∀ᶠ aa in 𝓝 (FL 0),actualOldBasedFrameY432 aa (ψL aa)=0)→
      (∀ᶠ aa in 𝓝 (FR 0),actualOldBasedFrameY432 aa (ψR aa)=0)→
      let F:=rawTopNativeTwoStageLocalPairMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U e∘Q
      ContDiffAt ℝ K F 0∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k F 0‖≤(C*(1+P:ℝ))^k:=by
  intro r C
  have h:=rawTopNativeSparseLocalPairMeanUniform432 (hNM:=hNM) T axialDecode member decode δF δQ Cn K
  refine ⟨h.1,h.2.1,?_⟩
  intro V q e ψL ψR P U b Q FL FR hLift hSize hAL hAR hzL hzR hψL hψR heL heR F
  refine h.2.2 V q e P ψL ψR ?_ ?_ ?_ ?_ ?_ hAL hAR hzL hzR hψL hψR heL heR
  · intro u v o
    exact actualPaperActualBasedPairDescriptorRetainedStage432 step.L step.J step.hL hNM _ T.lift _ hLift hSize q.1 u v o
  · intro u v o
    exact actualPaperActualBasedPairDescriptorRetainedStage432 step.L step.J step.hL hNM _ T.lift _ hLift hSize q.1 u v o
  · intro d
    exact actualPaperNativePreliminaryRetainedStage432 step.L step.J step.hL hNM _ T.lift _ hLift hSize q.1 _
  · intro d
    exact actualPaperNativePreliminaryRetainedStage432 step.L step.J step.hL hNM _ T.lift _ hLift hSize q.1 _
  · intro d
    exact (actualPaperNativeStraightRetained432 step.L step.hL hNM _ _ q.1).trans (by unfold P;omega)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCanonicalSparsePairMeanUniform432
