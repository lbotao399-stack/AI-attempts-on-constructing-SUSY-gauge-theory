import Step05ActualNativeActualNoiseTensorSemantic432
import Step05ActualNativeActualEmitterTensorForceReceiver432
import Step05ActualNativeFiniteOrderLineCoefficient432

/-! Exact literal original compact bond coefficient is the numbered
local tensor polynomial on the same original joint and coarse strike.
The true smooth successful bond source supplies all derivatives. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "X" => RawTopActualJointAllInput432 N M
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ


local instance :DecidableEq (RawTopNativeJointAllSlot432 N M):=Classical.decEq _
theorem rawTopNativeActualNoiseCoeffPolynomial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (k:ℕ)(p:Y)(B:RawTopPhysicalPotential432 M.val)
    (hs:∀e:Link M.val,ContDiffAt ℝ k (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0):
    rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδQ
      (rawTopOriginalJointFine432 N M p) (rawTopOriginalJointFrame432 N M p) B k=
      rawTopNativeTensorPolynomial432
        (fun e q=>(step.κ/2)*rawTopNativeActualNoiseBondTensor432
          (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e k q)
        (rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) p B)):=by
  classical
  let F:=rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad a b hδQ
  let w:=rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) p B
  let f:=fun e:Link M.val=>rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e
  have he:F=(fun u:X=>(step.κ/2) • ∑e:Link M.val,f e u):=by
    funext u
    exact rawTopNativeActualNoiseBondTraceLiteral432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad a b hδQ u
  have hF:ContDiffAt ℝ k F 0:=by
    rw [he]
    have hc:ContDiffAt ℝ k (fun _:X=>step.κ/2) 0:=contDiffAt_const
    have hsum:ContDiffAt ℝ k (fun u:X=>∑e:Link M.val,f e u) 0:=ContDiffAt.sum (fun e _=>hs e)
    exact hc.smul hsum
  have hLine:(fun t:ℝ=>F (t•w))=rawTopOriginalJointNoiseScalar432 G step.κ rad a b hδQ
      (rawTopOriginalJointFine432 N M p) (rawTopOriginalJointFrame432 N M p) B:=by
    funext t
    exact rawTopNativeJointNoiseFieldRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad a b hδQ
      (rawTopOriginalJointFine432 N M p) (rawTopOriginalJointFrame432 N M p) B t
  have h:=rawTopNativeActualNoiseTensorSemantic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad a b hδQ k w hs
  change (iteratedFDeriv ℝ k F 0 (fun _=>w))/(k.factorial:ℝ)=_ at h
  rw [←rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 F w k hF,hLine] at h
  unfold rawTopOriginalJointNoiseCoeff432
  rw [h]
  unfold rawTopNativeTensorPolynomial432
  simp_rw [mul_assoc,Finset.mul_sum]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseCoeffPolynomial432
