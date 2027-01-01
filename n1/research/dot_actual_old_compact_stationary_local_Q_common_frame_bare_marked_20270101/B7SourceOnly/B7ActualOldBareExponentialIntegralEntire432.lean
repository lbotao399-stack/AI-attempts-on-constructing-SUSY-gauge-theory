import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Exponential
import Mathlib.Tactic

/-! Original finite bare denominator complex continuation: bounded real
face sum a, integrable fixed collar-times-undivided Pf weight f. Does NOT
supply the uniform compensated physical-volume PartitionSize. -/
noncomputable section
namespace B7ActualOldBarePartition
open MeasureTheory Filter Topology
variable {X:Type*}[MeasurableSpace X](μ:Measure X)
variable (a:X→ℝ)(f:X→ℂ)(M:ℝ)

def exponentialIntegral (z:ℂ):ℂ :=∫x,Complex.exp (z*(a x:ℂ))*f x ∂μ

theorem bounded_exp_norm (z:ℂ)(x:X)(hM:0≤M)(ha:|a x|≤M):
    ‖Complex.exp (z*(a x:ℂ))‖≤Real.exp (‖z‖*M):=by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  exact (Complex.re_le_norm _).trans (by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _))

theorem actual_exponentialIntegral_entire
    (hM:0≤M)(ha:Measurable a)(hb:∀ᵐ x∂μ,|a x|≤M)(hf:Integrable f μ):
    Differentiable ℂ (exponentialIntegral μ a f):=by
  intro z
  let F:ℂ→X→ℂ:=fun q x=>Complex.exp (q*(a x:ℂ))*f x
  let F':ℂ→X→ℂ:=fun q x=>(a x:ℂ)*Complex.exp (q*(a x:ℂ))*f x
  let C:=M*Real.exp ((‖z‖+1)*M)
  have hFmeas:∀q,AEStronglyMeasurable (F q) μ:=fun q=>
    ((Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ha))).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hFint:Integrable (F z) μ:=by
    refine (hf.norm.const_mul (Real.exp (‖z‖*M))).mono' (hFmeas z) ?_
    filter_upwards [hb] with x hx
    rw [show F z x=Complex.exp (z*(a x:ℂ))*f x from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right (bounded_exp_norm a M z x hM hx) (norm_nonneg _)
  have hF'meas:AEStronglyMeasurable (F' z) μ:=
    ((Complex.continuous_ofReal.measurable.comp ha).aestronglyMeasurable.mul
      ((Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ha))).aestronglyMeasurable)).mul hf.aestronglyMeasurable
  have hbd:∀ᵐ x∂μ,∀q∈Metric.ball z 1,‖F' q x‖≤C*‖f x‖:=by
    filter_upwards [hb] with x hx
    intro q hq
    have hq':‖q‖≤‖z‖+1:=by
      have hdist:‖q-z‖<1:=by simpa [Metric.mem_ball,dist_eq_norm] using hq
      calc ‖q‖=‖(q-z)+z‖:=by congr 1;ring
           _≤‖q-z‖+‖z‖:=norm_add_le _ _
           _≤_:=by linarith
    simp only [F',norm_mul,Complex.norm_real,Real.norm_eq_abs,C]
    gcongr
    exact (bounded_exp_norm a M q x hM hx).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq' hM))
  have hd:∀ᵐ x∂μ,∀q∈Metric.ball z 1,HasDerivAt (F · x) (F' q x) q:=by
    refine Filter.Eventually.of_forall fun x q hq=>?_
    have h:=((hasDerivAt_id q).mul_const (a x:ℂ)).cexp
    simpa [F,F',mul_comm,mul_left_comm,mul_assoc] using h.mul_const (f x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (by norm_num : (0:ℝ)<1))
    (Filter.Eventually.of_forall hFmeas) hFint hF'meas hbd
    (hf.norm.const_mul C) hd).2.differentiableAt

end B7ActualOldBarePartition
