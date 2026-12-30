import XuGap.ActualU2GaugeMass
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quadratic loss for the actual Haar autocorrelation collar
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)

theorem bump_smooth : ContDiff ℝ 1 cutoffBump := by
  have t : ContDiff ℝ 1 traceReal := by
    let L := (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
    exact (Complex.reCLM.comp L).contDiff
  have form : cutoffBump = fun u => expNegInvGlue (1-240^2*(2-traceReal u)) := by
    funext u
    unfold cutoffBump expNegInvGlue
    split_ifs <;> first | rfl | linarith
  rw [form]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_const.sub t)))

theorem bump_price :
    ∃ K : ℝ, 0 < K ∧ ∀ u v : SU2,
      |cutoffBump (fundamental v) - cutoffBump (fundamental (u⁻¹*v))| ≤
        K * ‖(1:Mat2)-fundamental u‖ := by
  obtain ⟨C,b⟩ := (isCompact_closedBall (0:Mat2) 1).exists_bound_of_continuousOn
    (bump_smooth.continuous_fderiv le_rfl).continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro u v
  have inside (z : SU2) : fundamental z ∈ Metric.closedBall (0:Mat2) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,fund_norm_one]
  have g := (convex_closedBall (0:Mat2) (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => bump_smooth.differentiable le_rfl x) b (inside (u⁻¹*v)) (inside v)
  rw [Real.norm_eq_abs] at g
  have e : fundamental v - fundamental (u⁻¹*v) =
      star ((1:Mat2)-fundamental u)*fundamental v := by
    rw [fund_mul,fund_inv,star_sub,star_one,sub_mul,one_mul]
  refine g.trans (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    ?_ (norm_nonneg _) (by positivity))
  rw [e]
  refine (norm_mul_le _ _).trans_eq ?_
  rw [fund_norm_one,mul_one,norm_star]

def bump (v : SU2) := cutoffBump (fundamental v)

theorem translate_cost (u : SU2) :
    (∫ v : SU2, (bump v - bump (u⁻¹*v))^2 ∂gaugeHaar) =
      2 * (collar 1 - collar (fundamental u)) := by
  have c : Continuous bump := cutoffBump_continuous.comp fundamental_continuous
  have d : Continuous fun v : SU2 => bump (u⁻¹*v) :=
    c.comp (continuous_const.mul continuous_id)
  have int {f : SU2 → ℝ} (h : Continuous f) : Integrable f gaugeHaar :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have t := integral_mul_left_eq_self (μ:=gaugeHaar) (fun v => bump v*bump v) u⁻¹
  have id (v : SU2) : (bump v - bump (u⁻¹*v))^2 =
      (bump v*bump v + bump (u⁻¹*v)*bump (u⁻¹*v)) - 2*(bump v*bump (u⁻¹*v)) := by ring
  simp_rw [id]
  rw [integral_sub]
  rotate_left
  · exact (int (c.mul c)).add (int (d.mul d))
  · exact (int (c.mul d)).const_mul 2
  rw [integral_add (int (c.mul c)) (int (d.mul d)),t,integral_const_mul]
  simp only [bump,collar,star_one,one_mul,fund_mul,fund_inv]
  ring

theorem collar_difference :
    ∃ K : ℝ, 0 < K ∧ ∀ u : SU2,
      0 ≤ 2 * (collar 1 - collar (fundamental u)) ∧
      2 * (collar 1 - collar (fundamental u)) ≤ K^2 * ‖(1:Mat2)-fundamental u‖^2 := by
  obtain ⟨K,p,g⟩ := bump_price
  refine ⟨K,p,?_⟩
  intro u
  rw [←translate_cost]
  have c : Continuous bump := cutoffBump_continuous.comp fundamental_continuous
  have d : Continuous fun v : SU2 => (bump v - bump (u⁻¹*v))^2 :=
    (c.sub (c.comp (continuous_const.mul continuous_id))).pow 2
  refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
  have h (v : SU2) : (bump v - bump (u⁻¹*v))^2 ≤ K^2 * ‖(1:Mat2)-fundamental u‖^2 := by
    rw [←mul_pow,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (g u v) _
  simpa using integral_mono (μ:=gaugeHaar)
    (d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _) h

#print axioms XuGap.MagneticGrid.WilsonPatch.bump_smooth
#print axioms XuGap.MagneticGrid.WilsonPatch.bump_price
#print axioms XuGap.MagneticGrid.WilsonPatch.bump
#print axioms XuGap.MagneticGrid.WilsonPatch.translate_cost
#print axioms XuGap.MagneticGrid.WilsonPatch.collar_difference

end XuGap.MagneticGrid.WilsonPatch
