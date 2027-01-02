import Step05ActualNativeNumberedTensorForce432
import Step05ActualNativeJointAllBasis432
import Step05ActualNativeActualA0CubicWard432
import Step05ActualNativeActualCubicDifferentiable432
import Step05ActualNativeGaugeForceDerivative432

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
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _



local notation "X" => RawTopActualJointAllInput432 N M
local instance :DecidableEq (RawTopNativeJointAllSlot432 N M):=Classical.decEq _
def rawTopNativeJointTangentSlot432(j:RawTopOriginalJointTangent432 N M):RawTopNativeJointAllSlot432 N M:=
  match j with | .inl e=>.inl e | .inr e=>.inr (.inl e)

def rawTopNativeOriginalAllStrike432(v:Y)(B:RawTopPhysicalPotential432 M.val):X:=
  rawTopNativeJointStrike432 (N:=N) (M:=M) (rawTopOriginalJointFine432 N M v) (rawTopOriginalJointFrame432 N M v) B

theorem rawTopNativeOriginalAllStrikeUnit432(v:Y)(B:RawTopPhysicalPotential432 M.val)(j:RawTopOriginalJointTangent432 N M)(s:ℝ):
    rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) (v+s • rawTopOriginalNativeUnit432 N M j) B)=
      (fun e=>rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B) e+
        s*(if e=rawTopNativeJointTangentSlot432 (N:=N) (M:=M) j then 1 else 0)):=by
  funext e
  rcases e with e|e
  · cases j <;>simp [rawTopNativeOriginalAllStrike432,rawTopNativeJointAllRead432,rawTopNativeJointStrike432,
      rawTopOriginalJointFine432,rawTopOriginalJointFrame432,rawTopNativeJointTangentSlot432,rawTopOriginalNativeUnit432,Pi.single_apply,smul_eq_mul]
  · rcases e with e|e
    · cases j <;>simp [rawTopNativeOriginalAllStrike432,rawTopNativeJointAllRead432,rawTopNativeJointStrike432,
        rawTopOriginalJointFine432,rawTopOriginalJointFrame432,rawTopNativeJointTangentSlot432,rawTopOriginalNativeUnit432,Pi.single_apply,smul_eq_mul]
    · cases j <;>simp [rawTopNativeOriginalAllStrike432,rawTopNativeJointAllRead432,rawTopNativeJointStrike432,
        rawTopOriginalJointFine432,rawTopOriginalJointFrame432,rawTopNativeJointTangentSlot432,rawTopOriginalNativeUnit432,Pi.single_apply,smul_eq_mul]

variable {R:Type}[Fintype R]

theorem rawTopNativeActualEmitterTensorForceReceiver432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(old3:RawTopDirectC3Bank432)
    (P:R→(Fin 3→RawTopNativeJointAllSlot432 N M)→ℝ)
    (hPoly:∀v:Y,∀B:RawTopPhysicalPotential432 M.val,
      rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 v B=
      rawTopNativeTensorPolynomial432 P (rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B)))
    (B:RawTopPhysicalPotential432 M.val)(j:RawTopOriginalJointTangent432 N M):
    let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
    rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B j=
      rawTopNativeTensorForce432 P (rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B))
        (rawTopNativeJointTangentSlot432 (N:=N) (M:=M) j):=by
  intro v
  unfold rawTopOriginalNativeCubicForce432
  change deriv (fun s:ℝ=>rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 (v+s • rawTopOriginalNativeUnit432 N M j) B) 0=_
  have he:(fun s:ℝ=>rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3
    (v+s • rawTopOriginalNativeUnit432 N M j) B)=
      (fun s:ℝ=>rawTopNativeTensorPolynomial432 P (fun e=>
        rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B) e+
        s*(if e=rawTopNativeJointTangentSlot432 (N:=N) (M:=M) j then 1 else 0))):=by
    funext s
    rw [hPoly,rawTopNativeOriginalAllStrikeUnit432]
  rw [he]
  exact rawTopNativeTensorForceDeriv432 P _ _

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalAllStrikeUnit432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualEmitterTensorForceReceiver432
