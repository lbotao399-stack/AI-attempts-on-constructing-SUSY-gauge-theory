import RareIntegral.Split

/-! Use the exact exponential difference on the remaining portion of the segment. Principal and companion share one original amplitude at order zero. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open WickJets (priced)
open ProtectedIntegral (Form amplitude)
open scoped ContDiff
open Classical
variable {k N : ℕ} {R D A B L : ℝ} {z w : ℂ} {v : Fin k → Fin 3 → ℝ}

theorem interior_range (R : ℝ) (v : Fin k → Fin 3 → ℝ) : interior R v ∈ Set.Icc (0:ℝ) 1 :=
  Guarded.prod_unit _ (fun _ => inner_range _ _)

theorem segment (a : ℂ) (h : ‖a‖ ≤ B) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ‖Complex.exp (a*(r:ℂ))-1‖ ≤ (B*Real.exp B)*r ∧
    ‖Complex.exp a-Complex.exp (a*(r:ℂ))‖ ≤ (B*Real.exp B)*(1-r) := by
  have e : ‖a*(r:ℂ)‖ = ‖a‖*r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
  have c : ‖a*((1-r:ℝ):ℂ)‖ = ‖a‖*(1-r) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.2)]
  have hb := (norm_nonneg _).trans h
  constructor
  · refine (KernelJets.exp_error _).trans ?_
    rw [e,mul_right_comm B]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h hr.1) (Real.exp_le_exp.mpr
      ((mul_le_of_le_one_right (norm_nonneg _) hr.2).trans h))
      (Real.exp_nonneg _) (mul_nonneg hb hr.1)
  have eq : Complex.exp a - Complex.exp (a*(r:ℂ)) =
      (Complex.exp (a*((1-r:ℝ):ℂ))-1) * Complex.exp (a*(r:ℂ)) := by
    rw [sub_mul,← Complex.exp_add,one_mul,Complex.ofReal_sub,Complex.ofReal_one]
    congr 2
    ring
  rw [eq,norm_mul]
  refine (mul_le_mul (KernelJets.exp_error _) (Complex.norm_exp_le_exp_norm _)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc,← Real.exp_add,e,c,show ‖a‖*(1-r)+‖a‖*r = ‖a‖ by ring,mul_right_comm B]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hr.2))
    (Real.exp_le_exp.mpr h) (Real.exp_nonneg _) (mul_nonneg hb (sub_nonneg.mpr hr.2))

theorem split_bound (hw : ‖w‖ ≤ 1) :
    ‖principal R z w v‖ ≤ amplitude .exponent z * interior R v ∧
    ‖companion R z w v‖ ≤ amplitude .exponent z * (1-interior R v) := by
  have e : ‖-z*w‖ ≤ ‖z‖ := by
    rw [norm_mul,norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) hw
  simpa only [companion,principal,ProtectedIntegral.apply,amplitude,← mul_assoc,sub_sub_sub_cancel_right]
    using segment _ e _ (interior_range R v)

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.interior_range
#print axioms XuGap.RareIntegral.segment
#print axioms XuGap.RareIntegral.split_bound
