import Mathlib

/-! Original overlap Eq.(8), the finite zero-factor budget without
rounding: allocate log(3/2) of center deficit to each removed zero,
and the remaining harmonic deficit to Harnack on the same interval. -/
noncomputable section
namespace XuGap.ActualU03LogDeficitBudget948
open Finset

theorem factor_budget (m : ℕ) (loss : Fin m → ℝ) (H R C : ℝ)
    
    (hCenter : (m:ℝ)*Real.log (3/2)+R≤H)
    (hLoss : ∀ j,loss j≤4)
    (hHarmonic : C*R/8≤4/Real.log (3/2)*R) :
    (∑ j,loss j)+C*R/8 ≤ (4/Real.log (3/2))*H := by
  have hlog : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have hsum : (∑ j,loss j)≤4*(m:ℝ) := by
    calc
      _≤∑ _ : Fin m,(4:ℝ) := Finset.sum_le_sum (fun j _=>hLoss j)
      _=_:=by simp [mul_comm]
  calc
    _≤4*(m:ℝ)+(4/Real.log (3/2))*R:=add_le_add hsum hHarmonic
    _=(4/Real.log (3/2))*((m:ℝ)*Real.log (3/2)+R):=by field_simp [hlog.ne']; ring
    _≤_:=mul_le_mul_of_nonneg_left hCenter (by positivity)

/-- Harnack factor four on the interval of length 1/8
uses no extra unit of logarithmic deficit. -/
theorem exact_factor_budget (m : ℕ) (loss : Fin m → ℝ) (H R : ℝ)
    (hR : 0≤R)
    (hCenter : (m:ℝ)*Real.log (3/2)+R≤H)
    (hLoss : ∀ j,loss j≤4) :
    (∑ j,loss j)+4*R/8 ≤ (4/Real.log (3/2))*H := by
  have hlog : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have hlog2 : Real.log (3/2)≤1/2 := by
    convert Real.log_le_sub_one_of_pos (show (0:ℝ)<3/2 by norm_num) using 1; norm_num
  apply factor_budget m loss H R 4 hCenter hLoss
  have hcoef : (1/2:ℝ)≤4/Real.log (3/2) := (le_div_iff₀ hlog).mpr (by linarith)
  calc 4*R/8=(1/2:ℝ)*R := by ring
       _≤_:=mul_le_mul_of_nonneg_right hcoef hR

end XuGap.ActualU03LogDeficitBudget948
end
#print axioms XuGap.ActualU03LogDeficitBudget948.factor_budget
#print axioms XuGap.ActualU03LogDeficitBudget948.exact_factor_budget
