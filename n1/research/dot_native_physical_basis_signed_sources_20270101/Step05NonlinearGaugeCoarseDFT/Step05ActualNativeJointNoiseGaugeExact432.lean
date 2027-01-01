import Step05ActualNativeGaugePredictorDerivative432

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
def rawTopNativeGaugeCompensatedFrame432(rad:ℝ)(g:Site N.val→SU2)(U:Config N.val)(Φ:Site M.val→SU2):Site M.val→SU2:=
  fun y=>Φ y*rawTopOriginalCenter432 G rad U y*(g ((G).site y ((G).root y)))⁻¹*
    (rawTopOriginalCenter432 G rad (actualOldLocalGaugeField432 g U) y)⁻¹

theorem rawTopNativeJointBondGaugeExact432(rad:ℝ)(g:Site N.val→SU2)(U:Config N.val)
    (Φ:Site M.val→SU2)(hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(e:Link M.val):
    rawTopOriginalJointBond432 G rad (actualOldLocalGaugeField432 g U) a b hδQ
      (rawTopNativeGaugeCompensatedFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad g U Φ) e=
      rawTopOriginalJointBond432 G rad U a b hδQ Φ e:=by
  have hs:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsm,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδ.le hsmall
  have hQ:=actualOldNativeSharedRawUniformBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    actualOldNativeRawBorelUniformRadius432 hδ.le hερ hsm hBρ hBπ (hs.2.2.2 I) g U a b hδQ e
  unfold rawTopOriginalJointBond432 rawTopOriginalCenteredBond432 rawTopNativeGaugeCompensatedFrame432
  rw [hQ]
  simp_rw [actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
  group

theorem rawTopNativeJointNoiseGaugeExact432(κ rad:ℝ)(g:Site N.val→SU2)(U:Config N.val)
    (Φ:Site M.val→SU2)(B:Config M.val)(hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1):
    (κ/2)*∑e:Link M.val, (2-traceReal (fundamental (B e*(rawTopOriginalJointBond432 G rad
       (actualOldLocalGaugeField432 g U) a b hδQ
       (rawTopNativeGaugeCompensatedFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad g U Φ) e)⁻¹)))=
    (κ/2)*∑e:Link M.val, (2-traceReal (fundamental (B e*(rawTopOriginalJointBond432 G rad U a b hδQ Φ e)⁻¹))):=by
  simp_rw [rawTopNativeJointBondGaugeExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad g U Φ hδ hsmall a b hδQ]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointBondGaugeExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointNoiseGaugeExact432
