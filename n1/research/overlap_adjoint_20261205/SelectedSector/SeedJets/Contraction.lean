import SeedJets.Exponential

/-! The dyadic derivative bound tends to the derivative at the identity. Pull back by the actual inverse link using the chart identity on a neighborhood. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 HeldChart Matrix NormedSpace Filter Topology MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator ContDiff ENNReal

theorem dyadic (x v : Fin 3 → ℝ) (n : ℕ) :
    ‖fderiv ℝ forward x v‖ ≤ ‖fderiv ℝ forward (((1/2:ℝ)^n) • x) v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    have h := half_step (((1/2:ℝ)^(n+1)) • x) v
    rw [← add_smul,show (1/2:ℝ)^(n+1)+(1/2:ℝ)^(n+1) = (1/2:ℝ)^n by rw [pow_succ]; ring] at h
    exact h

theorem contraction (x v : Fin 3 → ℝ) :
    ‖fderiv ℝ forward x v‖ ≤ ‖generator v‖ := by
  have a : Tendsto (fun n : ℕ => (1/2:ℝ)^n • x) atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).smul_const x
  have b := (regular_exp.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have c := (b.norm.tendsto 0).comp a
  rw [derivative_zero] at c
  exact ge_of_tendsto c (Eventually.of_forall (dyadic x v))

theorem translated (x v : Fin 3 → ℝ) :
    generator (fderiv ℝ (translation (link x)⁻¹) x v) =
      fderiv ℝ forward x v * fundamental (link x)⁻¹ := by
  have a : HeldChart.regular (link x * (link x)⁻¹) := by
    rw [mul_inv_cancel]
    exact near_one.self_of_nhds
  have e : forward ∘ translation (link x)⁻¹ =ᶠ[𝓝 x]
      (fun y => forward y * fundamental (link x)⁻¹) := by
    filter_upwards [held_near a] with y hy
    exact congrArg fundamental hy
  have z : translation (link x)⁻¹ x = 0 := by
    rw [translation,mul_inv_cancel]
    exact log_one
  have d := regular_exp.differentiable (by simp)
  have h := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (d _) ((translate _).differentiable (by simp) _),
    z,derivative_zero,fderiv_mul_const' (d x)] at h
  exact DFunLike.congr_fun h v

theorem invariant (x v : Fin 3 → ℝ) :
    ‖generator (fderiv ℝ (translation (link x)⁻¹) x v)‖ ≤ ‖generator v‖ := by
  rw [translated,CStarRing.norm_mul_mem_unitary _ (unitary_link _)]
  exact contraction x v

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.dyadic
#print axioms XuGap.SeedJets.contraction
#print axioms XuGap.SeedJets.translated
#print axioms XuGap.SeedJets.invariant
