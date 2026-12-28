import XuGap.NativeGridMollifiedDerivative947
import XuGap.NativeGridWeightedConvolution947
namespace XuGap.NativeGridHessianEnergy947
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Convolution
open XuGap.NativeGridCells947 XuGap.NativeGridShift947 XuGap.NativeGridPeriodicLp947
open XuGap.NativeGridMollifier947 XuGap.NativeGridMollifiedDerivative947 XuGap.NativeGridKernelDerivative947
open XuGap.NativeGridWeightedConvolution947

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

def reflectedHessianNorm (ell:ℝ) (he:0<ell) (x:Position):ℝ :=
  ‖fderiv ℝ (fderiv ℝ (negativeKernel ell he)) x‖

theorem reflectedHessianNorm_continuous (ell:ℝ) (he:0<ell) : Continuous (reflectedHessianNorm ell he) :=
  ((((negativeKernel_contDiff ell he).fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).fderiv_right
    (by norm_num : 0+1≤(1:WithTop ℕ∞))).continuous).norm

theorem reflectedHessianNorm_integrable (ell:ℝ) (he:0<ell) : Integrable (reflectedHessianNorm ell he) volume :=
  (reflectedHessianNorm_continuous ell he).integrable_of_hasCompactSupport
    (((negativeKernel_compact ell he).fderiv ℝ).fderiv ℝ |>.norm)

theorem reflectedHessian_eq (ell:ℝ) (he:0<ell) (x:Position) :
    fderiv ℝ (fderiv ℝ (negativeKernel ell he)) x=fderiv ℝ (fderiv ℝ (smoothingDensity ell he)) (-x) := by
  have h1 : fderiv ℝ (negativeKernel ell he)=fun y=>(-1:ℝ) • fderiv ℝ (smoothingDensity ell he) (-y):=by
    funext y
    have hh:=fderiv_dilation (smoothingDensity ell he) ((smoothingDensity_contDiff ell he 1).differentiable (by norm_num)) 1 (-1) y
    simpa [negativeKernel,one_smul,neg_one_smul] using hh
  rw [h1]
  have hh:=fderiv_dilation (fderiv ℝ (smoothingDensity ell he))
    (((smoothingDensity_contDiff ell he 2).fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).differentiable (by norm_num)) (-1) (-1) x
  have heq : (fun y:Position=>(-1:ℝ) • fderiv ℝ (smoothingDensity ell he) ((-1:ℝ)•y)) =
      (fun y:Position=>(-1:ℝ) • fderiv ℝ (smoothingDensity ell he) (-y)) := by
    funext y
    rw [neg_one_smul]
  rw [heq] at hh
  have hn : (-1:ℝ)*(-1)=1:=by norm_num
  rw [hn,one_smul,neg_one_smul] at hh
  exact hh

theorem reflectedHessian_L1_scale (ell:ℝ) (he:0<ell) :
    (∫ x,reflectedHessianNorm ell he x)=ell⁻¹^2*(∫ x,‖fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) x‖) := by
  unfold reflectedHessianNorm
  simp_rw [reflectedHessian_eq ell he]
  rw [show (∫ x,‖fderiv ℝ (fderiv ℝ (smoothingDensity ell he)) (-x)‖) = ∫ x,‖fderiv ℝ (fderiv ℝ (smoothingDensity ell he)) x‖ from integral_neg_eq_self (f:=fun x:Position=>‖fderiv ℝ (fderiv ℝ (smoothingDensity ell he)) x‖) volume,smoothingDensity_fderiv2_L1_scale]

/-- Native chart smoothing Hessian is dominated by convolution of
the *actual* scalar Hessian norm and native grid norm, without
differentiating the piecewise constant grid. -/
theorem smoothStep_Hessian_norm (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) (x:Position) :
    ‖fderiv ℝ (fderiv ℝ (smoothStep n hn v ell he)) x‖≤
      ∫ w,reflectedHessianNorm ell he w*‖periodicStep n hn v (x-w)‖ := by
  let k:=reflectedHessianNorm ell he
  let B:=∫ w,k w * ‖periodicStep n hn v (x-w)‖
  have hB : 0 ≤ B := integral_nonneg (fun w=>mul_nonneg (show 0≤k w by unfold k reflectedHessianNorm; positivity) (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0≤B*‖a‖)
  intro b
  rw [smoothStep_directional_fderiv2]
  rw [←integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_self]
  have hk : Integrable k volume := reflectedHessianNorm_integrable ell he
  have hprod : Integrable (fun w=>k w*‖periodicStep n hn v (x-w)‖) volume:=by
    have hm : AEStronglyMeasurable (fun w:Position=>‖periodicStep n hn v (x-w)‖) volume :=
      ((periodicStep_measurable n hn v).comp (continuous_const.sub continuous_id).measurable).norm.aestronglyMeasurable
    have hh := hk.bdd_mul hm ⟨∑ j:Site n,‖v j‖,fun w=>by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact periodicStep_bound n hn v _⟩
    simpa only [mul_comm] using hh
  calc
    _≤∫ w,‖(fderiv ℝ (fderiv ℝ (negativeKernel ell he)) w a b) • periodicStep n hn v (x-w)‖:=norm_integral_le_integral_norm _
    _≤∫ w,(‖a‖*‖b‖)*(k w*‖periodicStep n hn v (x-w)‖):=by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun _=>norm_nonneg _)
      · exact hprod.const_mul _
      · filter_upwards with w
        rw [norm_smul]
        have h1:=((fderiv ℝ (fderiv ℝ (negativeKernel ell he)) w a)).le_opNorm b
        have h2:= (fderiv ℝ (fderiv ℝ (negativeKernel ell he)) w).le_opNorm a
        have h3:=h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        unfold k reflectedHessianNorm
        calc
          _≤((‖fderiv ℝ (fderiv ℝ (negativeKernel ell he)) w‖*‖a‖)*‖b‖)*‖periodicStep n hn v (x-w)‖:=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _=_:=by ring
    _=_:=by rw [integral_const_mul]; change _=B*‖a‖*‖b‖; ring

/-- Actual L² Hessian scale on the native periodic chart step:
the operator norm is integrated on the true unit cube and the
constant is the fixed unit-scale bump Hessian L¹ norm. -/
theorem smoothStep_Hessian_L2 (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) :
    (∫ x,‖fderiv ℝ (fderiv ℝ (smoothStep n hn v ell he)) x‖^2 ∂unitMeasure) ≤
      (ell⁻¹^2*(∫ w,‖fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) w‖))^2*
      ∫ x,‖periodicStep n hn v x‖^2∂unitMeasure := by
  letI := unitMeasure_probability
  let k:=reflectedHessianNorm ell he
  have hk : Integrable k volume := reflectedHessianNorm_integrable ell he
  have hk0 (w:Position):0≤k w:=by unfold k reflectedHessianNorm; positivity
  let B (x:Position):ℝ:=∫ w,k w*‖periodicStep n hn v (x-w)‖
  have hB0 (x:Position) : 0≤B x:=integral_nonneg (fun w=>mul_nonneg (hk0 w) (norm_nonneg _))
  have hc : Continuous B := by
    have hcs : HasCompactSupport k:=(((negativeKernel_compact ell he).fderiv ℝ).fderiv ℝ).norm
    have hl : LocallyIntegrable (fun x=>‖periodicStep n hn v x‖) volume:=by
      rw [locallyIntegrable_iff]
      intro K hK
      exact ((locallyIntegrable_iff.mp (periodicStep_locallyIntegrable n hn v)) K hK).norm
    have hh := hcs.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (reflectedHessianNorm_continuous ell he) hl
    exact hh
  let C:=∑ j:Site n,‖v j‖
  have hC : 0≤C:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hbound (x:Position) : ‖B x‖≤(∫ w,k w)*C:=by
    rw [Real.norm_of_nonneg (hB0 x),←integral_mul_const]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun w=>mul_nonneg (hk0 w) (norm_nonneg _))
    · exact hk.mul_const C
    · exact Filter.Eventually.of_forall (fun w=>mul_le_mul_of_nonneg_left (periodicStep_bound n hn v (x-w)) (hk0 w))
  have hI : Integrable (fun x=>B x^2) unitMeasure := by
    apply MemLp.integrable (q:=1) (by norm_num)
    apply MemLp.of_bound (hc.pow 2).aestronglyMeasurable (((∫ w,k w)*C)^2)
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh:=pow_le_pow_left₀ (norm_nonneg (B x)) (hbound x) 2
    simpa only [Real.norm_eq_abs,sq_abs] using hh
  have hpt (x:Position) : ‖fderiv ℝ (fderiv ℝ (smoothStep n hn v ell he)) x‖^2≤B x^2:=
    pow_le_pow_left₀ (norm_nonneg (fderiv ℝ (fderiv ℝ (smoothStep n hn v ell he)) x)) (smoothStep_Hessian_norm n hn v ell he x) 2
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) hI (Filter.Eventually.of_forall hpt)).trans
  have hh:=weighted_step_L2 n hn v k (reflectedHessianNorm_continuous ell he).measurable hk hk0
  change (∫ x,B x^2∂unitMeasure)≤ (∫ w,k w)^2*∫ x,‖periodicStep n hn v x‖^2∂unitMeasure at hh
  unfold k at hh
  rw [reflectedHessian_L1_scale] at hh
  exact hh

end
end XuGap.NativeGridHessianEnergy947
#print axioms XuGap.NativeGridHessianEnergy947.reflectedHessianNorm_continuous
#print axioms XuGap.NativeGridHessianEnergy947.reflectedHessianNorm_integrable
#print axioms XuGap.NativeGridHessianEnergy947.reflectedHessian_eq
#print axioms XuGap.NativeGridHessianEnergy947.reflectedHessian_L1_scale
#print axioms XuGap.NativeGridHessianEnergy947.smoothStep_Hessian_norm

#print axioms XuGap.NativeGridHessianEnergy947.smoothStep_Hessian_L2
