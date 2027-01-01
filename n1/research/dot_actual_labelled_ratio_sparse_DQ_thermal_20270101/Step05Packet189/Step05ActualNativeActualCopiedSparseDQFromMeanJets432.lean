import Step05ActualNativeSparseLocalPairNormalizedJet432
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


theorem rawTopNativeActualCopiedSparseDQFromMeanJets432(K:ℕ)(hδQ:δQ<1)
    (V:Config M.val)(q:ActualOldDirectCol432 N)(e:Link M.val)
    (a:Site M.val→TagA)(β:Link M.val→TagB)(ψL ψR:Bank→Z)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (c:Fin 3)(hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    let U:=centeredReplica (n:=N.val) step.L V
    let b:=actualOldDirectFrameInput432 N q
    let Q:=rawTopNativeCopiedFineMarkPullback432 (m:=M.val) step.L b
    let Mean:=rawTopNativeTwoStageLocalPairMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U e∘Q
    let F:=rawTopNativeTwoStageLocalPairPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U e∘Q
    rawBondOK432 G U a e→
    ContDiffAt ℝ (K+1:ℕ∞ω) ψL (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T e.1 U)→
    ContDiffAt ℝ (K+1:ℕ∞ω) ψR (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T (advance e.1 e.2) U)→
    (∀ᶠ U' in 𝓝 U,ψL (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T e.1 U')=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U' e.1∧rawSiteOK432 G U' e.1)→
    (∀ᶠ U' in 𝓝 U,ψR (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T (advance e.1 e.2) U')=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U' (advance e.1 e.2)∧rawSiteOK432 G U' (advance e.1 e.2))→
    ∀D:ℝ,1≤D→ContDiffAt ℝ (K+1:ℕ∞ω) Mean 0→
      (∀k:ℕ,k≤K+1→‖iteratedFDeriv ℝ k Mean 0‖≤D^k)→
    let C:=Classical.choose (rawTopNativeSparseNormalizedMeanJet432 (K+1) ((1-δQ)^2) (sq_pos_of_pos (sub_pos.mpr hδQ)))
    let P:=rawTopNativeCopiedExternalInput432 (n:=N.val) (m:=M.val) step.L
    let out:=rawTopNativeActualSelectedDQExternal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q a β e c∘P
    ContDiffAt ℝ K out 0∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k out 0‖≤‖rawTopColorCoeffCLM432 c‖*(C*D)*(2*(C*D))^k:=by
  intro U b Q Mean F hBond hψL hψR hNearL hNearR D hD hMean hJet C P out
  have h:=rawTopNativeSparseLocalPairNormalizedJet432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (K+1) hδQ V q e a β ψL ψR hδ hsmall
    hBond (by exact_mod_cast hψL) (by exact_mod_cast hψR) hNearL hNearR D hD (by exact_mod_cast hMean) hJet
  exact rawTopNativeActualSelectedDQSparseJet432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q a β hδQ.le e c hδ hsmall hmember P h.2.2.2.2 F K
    (by exact_mod_cast h.2.1) h.2.2.2.1 (C*D) (one_le_mul_of_one_le_of_one_le h.1 hD) h.2.2.1

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCopiedSparseDQFromMeanJets432
