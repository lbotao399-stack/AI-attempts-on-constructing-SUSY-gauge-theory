import Step05ActualNativeActualCopiedSparseDQFromMeanJets432
import Step05ActualNativeCanonicalSparsePairMeanUniform432
import Step05ActualNativeSparseBankBaseRead432
import Step05ActualNativeActualLocalWeakInside432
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


theorem rawTopNativeSparseLocalPairRadiusPos432(K:ℕ):0<rawTopNativeSparseLocalPairRadius432 K:=
    (Classical.choose_spec (Classical.choose_spec (rawTopNativeCopiedFineMarkRootedUniform432 K))).1

def rawTopNativeActualSparseWeakRadius432(K:ℕ)(δF:ℝ)(hδ:0<δF):ℝ:=
    Classical.choose (rawTopNativeActualWeakRadiusInside432
      (min (rawTopNativeSparseLocalPairRadius432 K) actualOldNativeUniformRho432) δF
      (lt_min (rawTopNativeSparseLocalPairRadiusPos432 K) actualOldNativeUniformThresholdSpec432.1) hδ)

theorem rawTopNativeActualCanonicalCopiedSparseDQUniform432(K:ℕ)(hδQ:δQ<1)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hLift:∀i j,|T.lift i j|≤((step.J+3)*step.L:ℕ))(hSize:2*((step.J+3)*step.L)≤N.val)
    (V:Config M.val)(q:ActualOldDirectCol432 N)(e:Link M.val)
    (a:Site M.val→TagA)(β:Link M.val→TagB)(c:Fin 3)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    let U:=centeredReplica (n:=N.val) step.L V
    let ε:=rawTopNativeActualSparseWeakRadius432 (K+1) δF hδ
    let r:=rawTopNativeSparseLocalPairRadius432 (K+1)
    let D:=rawTopNativeSparseLocalPairMeanCap432 (K+1)*(1+(16*(step.J+3)+15:ℕ):ℝ)
    let C:=Classical.choose (rawTopNativeSparseNormalizedMeanJet432 (K+1) ((1-δQ)^2) (sq_pos_of_pos (sub_pos.mpr hδQ)))
    let P:=rawTopNativeCopiedExternalInput432 (n:=N.val) (m:=M.val) step.L
    let out:=rawTopNativeActualSelectedDQExternal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q a β e c∘P
    0<ε∧(rawBondOK432 G U a e→
      (∀ᶠ U' in 𝓝 U,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift σ) i j o)≤ε)→
      (∀ᶠ U' in 𝓝 U,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift σ) i j o)≤ε)→
      ContDiffAt ℝ K out 0∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k out 0‖≤‖rawTopColorCoeffCLM432 c‖*(C*D)*(2*(C*D))^k):=by
  intro U ε r D C P out
  have hB:=rawTopNativeActualLocalWeakInside432 (hNM:=hNM) T axialDecode member decode δF δQ Cn r (rawTopNativeSparseLocalPairRadiusPos432 (K+1)) hδ hsmall
  refine ⟨hB.1,?_⟩
  intro hBond hNearL hNearR
  obtain ⟨ψL,hAL,hzL,hsL,heL,hBL⟩:=hB.2 e.1 U hNearL
  obtain ⟨ψR,hAR,hzR,hsR,heR,hBR⟩:=hB.2 (advance e.1 e.2) U hNearR
  have hM:=rawTopNativeCanonicalSparsePairMeanUniform432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (K+1)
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
    (by change ContDiffAt ℝ (K+1:ℕ) ψL (FL 0);rw [hFL];exact hsL.of_le (by simp))
    (by change ContDiffAt ℝ (K+1:ℕ) ψR (FR 0);rw [hFR];exact hsR.of_le (by simp))
    (by change ∀ᶠ aa in 𝓝 (FL 0),actualOldBasedFrameY432 aa (ψL aa)=0;rw [hFL];exact heL)
    (by change ∀ᶠ aa in 𝓝 (FR 0),actualOldBasedFrameY432 aa (ψR aa)=0;rw [hFR];exact heR)
  have hD:1≤D:=by
    unfold D
    have hp:0≤((16*(step.J+3)+15:ℕ):ℝ):=by positivity
    exact one_le_mul_of_one_le_of_one_le hM.2.1 (by linarith)
  exact rawTopNativeActualCopiedSparseDQFromMeanJets432 (hNM:=hNM) T axialDecode member decode δF δQ Cn K hδQ V q e a β ψL ψR hδ.le hsmall c hmember
    hBond (hsL.of_le (by simp)) (hsR.of_le (by simp)) hBL hBR D hD (by exact_mod_cast hCap.1) hCap.2

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCanonicalCopiedSparseDQUniform432
