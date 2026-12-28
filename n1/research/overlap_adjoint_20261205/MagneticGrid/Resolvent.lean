import GridShifts

/-!
# A linear regularization of the word with its exact normal equation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 430000
set_option maxRecDepth 4000

open Module Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {h : ℝ} {W : E →ₗ[ℂ] E} {u v : E}

def balancedAt (h : ℝ) (W : E →ₗ[ℂ] E) (u v : E) :=
  ∀ z, ⟪W z,W v⟫_ℂ = ((h^2:ℝ):ℂ)*⟪z,u-v⟫_ℂ

theorem inner_square (u : E) :
    ⟪u,u⟫_ℂ = ((‖u‖^2:ℝ):ℂ) := by
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem balanced_norm (hh : 0 < h) (b : balancedAt h W u v) :
    ‖v‖ ≤ ‖u‖ := by
  have a : ‖W v‖^2 + h^2*‖v‖^2 ≤ h^2*(‖v‖*‖u‖) := by
    have t := b v
    rw [inner_sub_right,inner_square,inner_square,mul_sub,eq_sub_iff_add_eq] at t
    have e := (congrArg norm t).le.trans (le_refl _)
    rw [←Complex.ofReal_mul,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at e
    exact e.trans (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (sq_nonneg _))
  by_contra! c
  have t := mul_lt_mul_of_pos_left c (lt_of_le_of_lt (norm_nonneg u) c)
  nlinarith only [a,sq_nonneg ‖W v‖,mul_lt_mul_of_pos_left t (pow_pos hh 2)]

theorem balanced_error (b : balancedAt h W u v) :
    ‖W v‖^2 + h^2*‖u-v‖^2 ≤ ‖W u‖*‖W v‖ := by
  have a := b (u-v)
  rw [map_sub,inner_sub_left,inner_square,inner_square,sub_eq_iff_eq_add] at a
  have q := norm_inner_le_norm (𝕜:=ℂ) (W u) (W v)
  rw [a,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),add_comm] at q
  exact q

theorem balanced_control (hh : 0 < h) (b : balancedAt h W u v) :
    ‖v‖ ≤ ‖u‖ ∧ ‖W v‖ ≤ ‖W u‖ ∧ 2*h*‖u-v‖ ≤ ‖W u‖ := by
  have a := balanced_error b
  refine ⟨balanced_norm hh b,?_,?_⟩
  · nlinarith only [a,mul_nonneg (sq_nonneg h) (sq_nonneg ‖u-v‖),
      sq_nonneg (‖W u‖-‖W v‖),norm_nonneg (W u),norm_nonneg (W v)]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [a,sq_nonneg (2*‖W v‖-‖W u‖)]

variable [FiniteDimensional ℂ E]

def normalEquation (h : ℝ) (W : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  ((h^2:ℝ):ℂ) • LinearMap.id + (LinearMap.adjoint W).comp W

theorem normal_balance (e : normalEquation h W v = ((h^2:ℝ):ℂ) • u) :
    balancedAt h W u v := by
  change ((h^2:ℝ):ℂ) • v + LinearMap.adjoint W (W v) = _ at e
  rw [add_comm,←eq_sub_iff_add_eq,←smul_sub] at e
  intro z
  rw [←LinearMap.adjoint_inner_right,e,inner_smul_right]

theorem normal_injective (hh : 0 < h) (W : E →ₗ[ℂ] E) :
    Function.Injective (normalEquation h W) := by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x a
  have e := balanced_norm hh (normal_balance (u:=0) (W:=W) (v:=x) (by rw [a,smul_zero]))
  exact norm_le_zero_iff.mp (e.trans_eq (norm_zero))

def regularize (hh : 0 < h) (W : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (LinearEquiv.ofInjectiveEndo _ (normal_injective hh W)).symm.toLinearMap.comp
    (((h^2:ℝ):ℂ) • LinearMap.id)

theorem regularize_balance (hh : 0 < h) (W : E →ₗ[ℂ] E) (u : E) :
    balancedAt h W u (regularize hh W u) := by
  apply normal_balance
  exact (LinearEquiv.ofInjectiveEndo _ (normal_injective hh W)).apply_symm_apply _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.inner_square
#print axioms XuGap.MagneticGrid.balanced_norm
#print axioms XuGap.MagneticGrid.balanced_error
#print axioms XuGap.MagneticGrid.balanced_control
#print axioms XuGap.MagneticGrid.normal_balance
#print axioms XuGap.MagneticGrid.normal_injective
#print axioms XuGap.MagneticGrid.regularize_balance
