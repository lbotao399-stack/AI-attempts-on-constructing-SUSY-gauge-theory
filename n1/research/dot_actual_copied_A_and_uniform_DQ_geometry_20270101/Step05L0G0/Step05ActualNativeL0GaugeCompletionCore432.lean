import Step05ActualNativeX0RtotGaugeIdentity432
import Step05ActualNativePfineRtot432
import Step05ActualNativeG0Positive432
import Step05ActualNativeColorQuaternionRead432
import Step05ActualNativeRawCenterFlatAllSitesCondition432
import Step05ReboundOriginalRtotCore432
import Step05ActualNativePureGaugeInput432
import Step05ActualNativeRawJointNoiseHomogeneous432
import Step05ReboundOriginalX0Core432
import Step05ActualNativeRawCenterFlatAllSites432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualOriginalNormalizedMeanGeneric432
import ActualOldNativeChosenLogBasedMin432
import ActualOldNativeRawSelectedFrameFromBasedLogs432
import Step05ActualOriginalProtectedRootSmoothCore432


/-! Actual chosen compact log branch on complete inserted
physical input, not a freely supplied continuous log selection.
Uniform rawSiteOK persists, the actual h/c logs remain in a
single uniform weak chart and satisfy Y=0. The smooth IFT branch
must equal them locally by the same chart's injectivity. The
multivariate smoothness is on the original stored-link input. -/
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

theorem rawTopActualL0Rtot432(rad:ℝ)
    (hX:rawTopOriginalX0432 N M G rad step*rawTopOriginalRtot432 N M G=1):
    rawTopOriginalL0432 N M G rad step*rawTopOriginalRtot432 N M G=rawTopOriginalG0432 N step:=by
  let H:=rawTopOriginalG0432 N step
  let T0:=rawTopOriginalT0432 N step
  let α:=((step.L:ℝ)⁻¹)^2
  let D:Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalGaugeSite432 N) ℝ:=α • 1
  have hTG:T0*H=D:=rawTopActualT0G0432 (N:=N) step
  have hM:(rawTopOriginalRfine432 N)ᵀ*rawTopOriginalRfine432 N=H-D:=by
    unfold H D α rawTopOriginalG0432
    abel
  unfold rawTopOriginalL0432
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,rawTopActualPfineRtot432,hM,Matrix.mul_assoc,hX,mul_one]
  change (1+T0+T0^2+T0^3)*(H-D)+α • T0^3=H
  have hsm:α • T0^3=T0^3*D:=by simp [D,Matrix.mul_smul]
  rw [hsm]
  calc
    _=H+(1+T0+T0^2)*(T0*H-D):=by noncomm_ring
    _=H:=by rw [hTG,sub_self,mul_zero,add_zero]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualL0Rtot432
