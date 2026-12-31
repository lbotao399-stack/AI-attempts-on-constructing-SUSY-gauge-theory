import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The square-root singularity of a single removed zero has
a uniform integral on intervals near its real projection. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Selection
namespace Disk
variable {a b R M x y : ℝ} {c w z : ℂ} {f g : ℂ → ℂ}

def pole (x : ℝ) := |x| ^ (-(1/2:ℝ))

lemma pole_nonneg (x : ℝ) : 0 ≤ pole x :=
  Real.rpow_nonneg (abs_nonneg x) _

lemma half_pole (hr : 0 < R) :
    IntervalIntegrable pole volume 0 R ∧
    (∫ x in (0:ℝ)..R, pole x) = 2 * Real.sqrt R := by
  have he : EqOn pole (fun x : ℝ => x ^ (-(1/2:ℝ))) (uIcc 0 R) := by
    rw [uIcc_of_le hr.le]
    intro x hx
    simp only [pole,abs_of_nonneg hx.1]
  have hk : (-1:ℝ) < -(1/2:ℝ) := by norm_num
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.le]
    rw [uIcc_of_le hr.le] at he
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hk)).congr_fun he.symm measurableSet_Icc
  rw [intervalIntegral.integral_congr he,integral_rpow (Or.inl hk),
    show -(1/2:ℝ)+1 = 1/2 by norm_num,Real.zero_rpow (by norm_num),← Real.sqrt_eq_rpow]
  ring

lemma whole_pole (hr : 0 < R) :
    IntervalIntegrable pole volume (-R) R ∧
    (∫ x in (-R)..R, pole x) = 4 * Real.sqrt R := by
  have h := half_pole hr
  have he : (fun x : ℝ => pole (0-x)) = pole := funext fun x => by simp [pole]
  have hi := (h.1.comp_sub_left 0).symm
  rw [he,sub_zero,zero_sub] at hi
  have hu : (∫ x in -R..(0:ℝ), pole x) = 2 * Real.sqrt R := by
    have hp := intervalIntegral.integral_comp_sub_left (a:=-R) (b:=0) pole 0
    rwa [he,sub_zero,zero_sub,neg_neg,h.2] at hp
  refine ⟨hi.trans h.1,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi h.1,hu,h.2]
  ring

def kernel (R y x : ℝ) := Real.sqrt R * pole (x-y)

lemma kernel_nonneg (R y x : ℝ) : 0 ≤ kernel R y x :=
  mul_nonneg (Real.sqrt_nonneg _) (pole_nonneg _)

lemma kernel_formula (hr : 0 < R) (hx : x ≠ y) :
    kernel R y x = Real.exp ((Real.log R - Real.log |x-y|)/2) := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  rw [Real.exp_half,Real.exp_sub,Real.exp_log hr,Real.exp_log hp,Real.sqrt_div hr.le,
    kernel,pole,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]

lemma kernel_integral (hr : 0 < R) (y : ℝ) :
    IntegrableOn (kernel R y) (Ioc (y-R) (y+R)) ∧
    (∫ x in Ioc (y-R) (y+R), kernel R y x) = 4*R := by
  have h := whole_pole hr
  have he : y-R ≤ y+R := by linarith
  have hi := h.1.comp_sub_right y
  rw [add_comm (-R),← sub_eq_add_neg,add_comm R] at hi
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le he).mp hi).const_mul _,?_⟩
  unfold kernel
  rw [integral_const_mul,← intervalIntegral.integral_of_le he,
    intervalIntegral.integral_comp_sub_right,add_sub_cancel_left,
    show y-R-y = -R by ring,h.2,mul_left_comm,Real.mul_self_sqrt hr.le]

end Disk
end ChargeLimit.Selection
