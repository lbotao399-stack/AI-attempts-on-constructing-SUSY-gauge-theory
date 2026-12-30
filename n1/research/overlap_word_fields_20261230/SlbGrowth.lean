import SlbAdjoint
import SlbDyadic

/-! Lift the eventual diagonal bound from single words to every coefficient
vector. The resulting uniform estimate annihilates the entire null space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open OsReflection
namespace SlabFields
variable {W H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {q : (W →₀ ℂ) →ₗ[ℂ] H} {K : W → W → ℂ} {A D : Module.End ℂ (W →₀ ℂ)}
  {γ : ℝ}

theorem orbit_bound (k : ∀ u v, ⟪q u,q v⟫_ℂ = form K u v) (r : Reflected K A D)
    (a : Growth K A D γ) (u : W →₀ ℂ) :
    ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ‖q (((D*A)^(2^j)) u)‖ ≤ C * (γ^2)^(2^j : ℕ) := by
  induction u using OsReflection.generate with
  | zero => exact ⟨0,Eventually.of_forall (by simp)⟩
  | add u v i j =>
    obtain ⟨C,c⟩ := i
    obtain ⟨E,e⟩ := j
    refine ⟨C+E,?_⟩
    filter_upwards [c,e] with n h t
    rw [map_add,map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h t)
  | scale z u i =>
    obtain ⟨C,c⟩ := i
    refine ⟨‖z‖*C,?_⟩
    filter_upwards [c] with n h
    rw [map_smul,map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  | single w =>
    obtain ⟨C,c⟩ := a w
    refine ⟨√|C|,?_⟩
    filter_upwards [(tendsto_add_atTop_nat 1).eventually c] with j h
    apply le_of_sq_le_sq _ (by positivity)
    rw [double_power (square_symmetric k r),k]
    refine h.trans ?_
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _),← pow_mul (γ^2) (2^j : ℕ) 2,← pow_succ (2 : ℕ)]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

theorem estimate (k : ∀ u v, ⟪q u,q v⟫_ℂ = form K u v) (g : 0 ≤ γ)
    (r : Reflected K A D) (a : Growth K A D γ) (u : W →₀ ℂ) :
    ‖q (A u)‖ ≤ γ * ‖q u‖ := by
  let f := fun j : ℕ => ‖q (((D*A)^(2^j)) u)‖
  have z (j : ℕ) : f j ^ 2 ≤ ‖q u‖ * f (j+1) := by
    unfold f
    rw [double_power (square_symmetric k r)]
    exact norm_inner_le_norm _ _
  have d := dyadic f (norm_nonneg _) (sq_nonneg γ) (orbit_bound k r a u) z
  simp only [f,pow_zero,pow_one,Module.End.mul_apply] at d
  have e : ‖q (A u)‖ ^ 2 = ‖⟪q u,q (D (A u))⟫_ℂ‖ := by
    rw [← adjoint_span k r,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [e]
  refine (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left d (norm_nonneg _)).trans_eq ?_)
  ring

#print axioms SlabFields.orbit_bound
#print axioms SlabFields.estimate
end SlabFields
