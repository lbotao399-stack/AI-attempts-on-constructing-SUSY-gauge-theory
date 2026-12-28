import PairLetters

/-!
# Operator norm of one color-singlet reading and its exact projected error
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open scoped ComplexConjugate
variable {u v w t : Fields n} {f g : Site n → ℝ}

def unitTest (f : Site n → ℝ) := ∀ x, |f x| ≤ 1

theorem probe_unit (n : ℕ) [NeZero n] (r : ℝ) (K : ℕ) : unitTest (gridProbe n r K) := by
  intro x
  rw [gridProbe,abs_of_nonneg (profile_unit _).1]
  exact (profile_unit _).2

theorem coefficient_bound (p : unitTest f) (u v : Fields n) :
    ‖coeff f (asSite u) (asSite v)‖ ≤ ‖u‖*‖v‖ := by
  have e (x : Site n) : ‖(f x:ℂ)*⟪u x,v x⟫_ℂ‖ ≤ ‖u x‖*‖v x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (p x)).trans (norm_inner_le_norm _ _)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => e x).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem fieldJ_norm (u : Fields n) : ‖gridJ physicalJ u‖ = ‖u‖ := by
  have a := field_anti u u
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,map_pow] at a
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_pow]
  simpa using a

theorem form_bound (p : unitTest f) (u v : Fields n) : ‖pairForm f u v‖ ≤ ‖u‖*‖v‖ := by
  rw [pairForm_eq,norm_neg]
  refine (coefficient_bound p _ _).trans ?_
  rw [fieldJ_norm]
  exact mul_le_mul_of_nonneg_left (projection_contraction (physicalPlus n) _) (norm_nonneg _)

theorem form_skew (f : Site n → ℝ) (u v : Fields n) : pairForm f u v = -pairForm f v u := by
  rw [pairForm,pairForm,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold siteMinor minorPair
  ring

theorem form_sub (f : Site n → ℝ) (u v w : Fields n) :
    pairForm f (u-v) w = pairForm f u w - pairForm f v w := by
  rw [pairForm_eq,map_sub,coeff_sub_left,pairForm_eq,pairForm_eq]
  abel

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.probe_unit
#print axioms XuGap.MagneticGrid.coefficient_bound
#print axioms XuGap.MagneticGrid.fieldJ_norm
#print axioms XuGap.MagneticGrid.form_bound
#print axioms XuGap.MagneticGrid.form_skew
#print axioms XuGap.MagneticGrid.form_sub
