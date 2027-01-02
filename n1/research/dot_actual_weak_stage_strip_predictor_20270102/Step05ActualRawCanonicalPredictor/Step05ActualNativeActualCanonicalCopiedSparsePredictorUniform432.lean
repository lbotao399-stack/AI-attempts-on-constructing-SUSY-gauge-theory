import Step05ActualNativeActualCanonicalCopiedSparseDQUniform432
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


theorem rawTopNativeActualCanonicalCopiedSparsePredictorUniform432(K:ℕ)(hδQ:δQ<1)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hLift:∀i j,|T.lift i j|≤((step.J+3)*step.L:ℕ))(hSize:2*((step.J+3)*step.L)≤N.val)
    (V:Config M.val)(q:ActualOldDirectCol432 N)(e:Link M.val)
    (a:Site M.val→TagA)(β:Link M.val→TagB):
    let U:=centeredReplica (n:=N.val) step.L V
    let ε:=rawTopNativeActualSparseWeakRadius432 K δF hδ
    let r:=rawTopNativeSparseLocalPairRadius432 K
    let D:=rawTopNativeSparseLocalPairMeanCap432 K*(1+(16*(step.J+3)+15:ℕ):ℝ)
    let C:=Classical.choose (rawTopNativeSparseNormalizedMeanJet432 K ((1-δQ)^2) (sq_pos_of_pos (sub_pos.mpr hδQ)))
    0<ε∧(rawBondOK432 G U a e→
      (∀ᶠ U' in 𝓝 U,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift σ) i j o)≤ε)→
      (∀ᶠ U' in 𝓝 U,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift σ) i j o)≤ε)→
      ∃F:Y→Mat2,1≤C∧1≤D∧ContDiffAt ℝ K F 0∧
        (∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k F 0‖≤(C*D)^k)∧
        ((rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ.le e∘
          rawTopNativeCopiedFineMarkPullback432 (m:=M.val) step.L (actualOldDirectFrameInput432 N q))=ᶠ[𝓝 0] F)∧
        (∀ᶠ u in 𝓝 (0:ActualFrameInput M.val),rawSiteOK432 G (actualOldPhysicalInsertedField432 U (rawTopNativeCopiedExternalInput432 step.L u)) e.1∧
          rawSiteOK432 G (actualOldPhysicalInsertedField432 U (rawTopNativeCopiedExternalInput432 step.L u)) (advance e.1 e.2)∧
          rawBondOK432 G (actualOldPhysicalInsertedField432 U (rawTopNativeCopiedExternalInput432 step.L u)) a e)):=by

  intro U ε r D C
  have hB:=rawTopNativeActualLocalWeakInside432 (hNM:=hNM) T axialDecode member decode δF δQ Cn r (rawTopNativeSparseLocalPairRadiusPos432 K) hδ hsmall
  refine ⟨hB.1,?_⟩
  intro hBond hNearL hNearR
  obtain ⟨ψL,hAL,hzL,hsL,heL,hBL⟩:=hB.2 e.1 U hNearL
  obtain ⟨ψR,hAR,hzR,hsR,heR,hBR⟩:=hB.2 (advance e.1 e.2) U hNearR
  have hM:=rawTopNativeCanonicalSparsePairMeanUniform432 (hNM:=hNM) T axialDecode member decode δF δQ Cn K
  let b:=actualOldDirectFrameInput432 N q
  let Q:=rawTopNativeCopiedFineMarkPullback432 (m:=M.val) step.L b
  let FL:=rawTopNativeTwoStageActualBasedBank432 U (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1)∘Q
  let FR:=rawTopNativeTwoStageActualBasedBank432 U (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2))∘Q
  have hFL:FL 0=actualOldNativePhysicalBasedBank432 (hNM:=hNM) T e.1 U:=rawTopNativeSparseBankBaseRead432 (hNM:=hNM) T U e.1 b
  have hFR:FR 0=actualOldNativePhysicalBasedBank432 (hNM:=hNM) T (advance e.1 e.2) U:=rawTopNativeSparseBankBaseRead432 (hNM:=hNM) T U (advance e.1 e.2) b
  have hCap:=hM.2.2 V q e ψL ψR hLift hSize
    (by change ‖FL 0-actualOldBasedFlatBank432‖<r;rw [hFL];exact hAL)
    (by change ‖FR 0-actualOldBasedFlatBank432‖<r;rw [hFR];exact hAR)
    (by change ‖ψL (FL 0)‖<r;rw [hFL];exact hzL)
    (by change ‖ψR (FR 0)‖<r;rw [hFR];exact hzR)
    (by change ContDiffAt ℝ K ψL (FL 0);rw [hFL];exact hsL.of_le (by simp))
    (by change ContDiffAt ℝ K ψR (FR 0);rw [hFR];exact hsR.of_le (by simp))
    (by change ∀ᶠ aa in 𝓝 (FL 0),actualOldBasedFrameY432 aa (ψL aa)=0;rw [hFL];exact heL)
    (by change ∀ᶠ aa in 𝓝 (FR 0),actualOldBasedFrameY432 aa (ψR aa)=0;rw [hFR];exact heR)
  have hD:1≤D:=by
    unfold D
    have hp:0≤((16*(step.J+3)+15:ℕ):ℝ):=by positivity
    exact one_le_mul_of_one_le_of_one_le hM.2.1 (by linarith)
  have h:=rawTopNativeSparseLocalPairNormalizedJet432 (hNM:=hNM) T axialDecode member decode δF δQ Cn K hδQ V q e a β ψL ψR hδ.le hsmall
    hBond (hsL.of_le (by simp)) (hsR.of_le (by simp)) hBL hBR D hD hCap.1 hCap.2
  exact ⟨rawTopNativeTwoStageLocalPairPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U e∘Q,h.1,hD,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCanonicalCopiedSparsePredictorUniform432
