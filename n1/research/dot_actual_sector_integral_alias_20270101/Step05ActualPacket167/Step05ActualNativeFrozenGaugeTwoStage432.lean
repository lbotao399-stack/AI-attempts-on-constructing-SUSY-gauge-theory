import Step05ActualNativeTwoStageInsertedFactor432
import ActualOldNativePhysicalPauliInsertedCurve432
import ActualOldNativeCurvatureGaugeFlatDeltaRebound432

/-! Freeze one true gauge transformation at the selected weak base;
apply that same g to every varied input. Its actual color rotation is
a continuous linear map with before-period norm≤3. Exact physical
single/two-stage insertion covariance, no derivative of gauge choice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdjointPathLipschitz851
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]
local notation "A"=>ActualFrameInput n

theorem rawTopNativeFrozenAdjColorAbs432(u:SU2)(i j:Fin 3):|adjColor u i j|≤1:=by
  rw [adjColor_eq_colorCoeff]
  have h:=actualOldColorCoeffNorm432 (fundamental u*colorBasis j*star (fundamental u)) i
  refine h.trans ?_
  calc
    _≤‖fundamental u*colorBasis j‖*‖star (fundamental u)‖:=norm_mul_le _ _
    _≤(‖fundamental u‖*‖colorBasis j‖)*‖star (fundamental u)‖:=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _=_:=by rw [←fund_inv,fund_norm_one,fund_norm_one,physicalColorBasisNorm];norm_num

def rawTopNativeFrozenGaugeInputCLM432(g:Site n→SU2):A→L[ℝ]A:=
  LinearMap.toContinuousLinearMap {
    toFun:=actualOldFrameInputGauge432 g
    map_add':=by
      intro a b
      funext e
      simp [actualOldFrameInputGauge432,actualOldRootColorRotate432,mul_add,Finset.sum_add_distrib,Pi.add_apply]
    map_smul':=by
      intro t a
      exact actualOldFrameInputGaugeSmul432 g t a }

theorem rawTopNativeFrozenGaugeInputNorm432(g:Site n→SU2):‖rawTopNativeFrozenGaugeInputCLM432 g‖≤3:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro e
  change |actualOldFrameInputGauge432 g a e|≤3*‖a‖
  unfold actualOldFrameInputGauge432 actualOldRootColorRotate432
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _≤∑j:Fin 3,‖a‖:=by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have h:=rawTopNativeFrozenAdjColorAbs432 (g e.1.1) e.2 j
      have hA:|a (e.1,j)|≤‖a‖:=by simpa [Real.norm_eq_abs] using norm_le_pi_norm a (e.1,j)
      simpa using mul_le_mul h hA (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    _=_:=by simp <;> ring

theorem rawTopNativeFrozenGaugeTwoStage432(g:Site n→SU2)(U:Config n)(p:A×A):
    rawTopNativeTwoStageInsertedField432 (actualOldJetGaugeField432 g U)
      (rawTopNativeFrozenGaugeInputCLM432 g p.1,rawTopNativeFrozenGaugeInputCLM432 g p.2)=
      actualOldJetGaugeField432 g (rawTopNativeTwoStageInsertedField432 U p):=by
  unfold rawTopNativeTwoStageInsertedField432
  change actualOldPhysicalInsertedField432 (actualOldPhysicalInsertedField432 (actualOldJetGaugeField432 g U)
      (actualOldFrameInputGauge432 g p.1)) (actualOldFrameInputGauge432 g p.2)=_
  rw [actualOldNativePhysicalInsertedGauge432,actualOldNativePhysicalInsertedGauge432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFrozenGaugeInputNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFrozenGaugeTwoStage432
