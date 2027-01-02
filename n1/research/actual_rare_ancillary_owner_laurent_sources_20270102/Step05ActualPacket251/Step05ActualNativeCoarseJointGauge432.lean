import Step05ActualNativeJointNoiseGaugeExact432
import Step05ActualNativeSignedFineGroupGauge432

/-! Actual simultaneous coarse gauge transformation of the centered
physical frame and original outgoing compact bond. The five-factor
noise is conjugated at the true coarse root and its trace preserved.
No fine-frame selector is differentiated or varied in this identity. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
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
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ

/-! Actual nonlinear original joint noise is exactly gauge invariant
when the independent coarse frame is transformed by the true
selected rooted predictor/center compensation. Same physical U,
actual h-specific rooted selection, no generic equivariance callback. -/
theorem rawTopNativeCoarseJointBondGauge432(rad:ℝ)(g:Site M.val→SU2)(U:Config N.val)
    (Φ:Site M.val→SU2)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(e:Link M.val):
    rawTopOriginalJointBond432 G rad U a b hδQ (fun y=>g y*Φ y) e=
      g e.1*rawTopOriginalJointBond432 G rad U a b hδQ Φ e*(g (advance e.1 e.2))⁻¹:=by
  unfold rawTopOriginalJointBond432
  group

theorem rawTopNativeCoarseJointNoiseGauge432(κ rad:ℝ)(g:Site M.val→SU2)(U:Config N.val)
    (Φ:Site M.val→SU2)(B:Config M.val)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1):
    (κ/2)*∑e:Link M.val, (2-traceReal (fundamental (actualOldLocalGaugeField432 g B e*
      (rawTopOriginalJointBond432 G rad U a b hδQ (fun y=>g y*Φ y) e)⁻¹)))=
    (κ/2)*∑e:Link M.val, (2-traceReal (fundamental (B e*(rawTopOriginalJointBond432 G rad U a b hδQ Φ e)⁻¹))):=by
  apply congrArg (fun z:ℝ=>(κ/2)*z)
  apply Finset.sum_congr rfl
  intro e _
  rw [rawTopNativeCoarseJointBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad g U Φ a b hδQ e]
  have he:actualOldLocalGaugeField432 g B e*
      (g e.1*rawTopOriginalJointBond432 G rad U a b hδQ Φ e*(g (advance e.1 e.2))⁻¹)⁻¹=
      g e.1*(B e*(rawTopOriginalJointBond432 G rad U a b hδQ Φ e)⁻¹)*(g e.1)⁻¹:=by
    unfold actualOldLocalGaugeField432
    group
  rw [he,fund_mul,fund_mul,fund_inv]
  apply congrArg (fun z:ℝ=>2-z)
  unfold traceReal
  rw [Matrix.trace_mul_comm,←mul_assoc,fund_unitaryL,one_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseJointBondGauge432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseJointNoiseGauge432
