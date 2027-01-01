import Step05ActualNativeTwoStageActualPredictorModel432
import ActualOldNativeJointSameBorelWeakGiven432
import ActualOldNativePhysicalInputInsertionContinuous432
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
local notation "r" => fineCenter step.L step.hL hNM y
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "Y"=>A×A
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I

theorem rawTopNativeTwoStageInsertedContinuous432(U0:Config N.val):Continuous (rawTopNativeTwoStageInsertedField432 U0):=by
  apply continuous_pi
  intro e
  unfold rawTopNativeTwoStageInsertedField432 actualOldPhysicalInsertedField432
  have h1:Continuous (fun p:Y=>actualFrameExpGroup (fun c=>p.1 (e,c))):=
    actualOldNativeFrameExpGroupContinuous432.comp (continuous_pi fun c=>(continuous_apply (e,c)).comp continuous_fst)
  have h2:Continuous (fun p:Y=>actualFrameExpGroup (fun c=>p.2 (e,c))):=
    actualOldNativeFrameExpGroupContinuous432.comp (continuous_pi fun c=>(continuous_apply (e,c)).comp continuous_snd)
  exact h2.mul (h1.mul continuous_const)

theorem rawTopNativeTwoStageInsertedZero432(U0:Config N.val):rawTopNativeTwoStageInsertedField432 U0 0=U0:=by
  unfold rawTopNativeTwoStageInsertedField432
  simp [actualOldPhysicalInsertedFieldZero432]

theorem rawTopNativeTwoStageModelLogPhysical432(ψ:F→Z)(U0:Config N.val)(y:Site M.val)(p:Y):
    rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψ U0 y p=
      ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y (rawTopNativeTwoStageInsertedField432 U0 p)):=by
  unfold rawTopNativeTwoStageModelLog432
  congr 1
  funext i j o x y
  unfold rawTopNativeTwoStageActualBasedBank432 actualOldNativePhysicalBasedBank432 rawTopNativeTwoStageInsertedField432
  rw [actualOldPhysicalPairMatrixInsertion432]

theorem rawTopNativeTwoStageWeakGerm432(ψ:F→Z)(U0:Config N.val)(y:Site M.val)(ε:ℝ)
    (hε:0≤ε)(hεδ:ε<δF)(hεu:ε≤actualOldNativeUniformDeltaF432)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hRad:∀bank:F,∀z:Z,‖bank-actualOldBasedFlatBank432‖≤ε→‖z‖≤3*actualOldNativeUniformLogBound432 ε→actualOldBasedFrameY432 bank z=0→ψ bank=z)
    (hNear:∀ᶠ U' in 𝓝 U0,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤ε):
    ∀ᶠ p in 𝓝 (0:Y),rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψ U0 y p=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (rawTopNativeTwoStageInsertedField432 U0 p) y∧
      rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) y:=by
  have ht:Tendsto (rawTopNativeTwoStageInsertedField432 U0) (𝓝 (0:Y)) (𝓝 U0):=by
    have hh:Tendsto (rawTopNativeTwoStageInsertedField432 U0) (𝓝 (0:Y))
        (𝓝 (rawTopNativeTwoStageInsertedField432 U0 0)):=
      (rawTopNativeTwoStageInsertedContinuous432 (N:=N) U0).continuousAt.tendsto
    simpa only [rawTopNativeTwoStageInsertedZero432] using hh
  filter_upwards [ht.eventually hNear] with p hp
  refine ⟨?_,?_⟩
  · rw [rawTopNativeTwoStageModelLogPhysical432]
    exact actualOldNativeJointSameBorelWeakGiven432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
      (rawTopNativeTwoStageInsertedField432 U0 p) ε hε hεδ hεu hsmall hp ψ hRad
  · intro i j o σ
    rw [←actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (rawTopNativeTwoStageInsertedField432 U0 p) y i j o σ]
    exact (hp σ i j o).trans_lt hεδ

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageInsertedContinuous432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageModelLogPhysical432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageWeakGerm432
