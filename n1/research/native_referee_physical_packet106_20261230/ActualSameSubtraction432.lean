import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
noncomputable section
namespace ActualSameSubtraction432

theorem exp_gap {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |Real.exp x - Real.exp y| ≤ Real.exp B * |x-y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.exp x), abs_sub_comm x]
    exact this hy hx (le_of_not_ge h)
  have hd : 0 ≤ x-y := sub_nonneg.mpr h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg hd]
  have he := Real.add_one_le_exp (y-x)
  have hp : Real.exp (y-x) * Real.exp x = Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_nonneg x)
  rw [hp] at hm
  calc
    Real.exp x - Real.exp y ≤ Real.exp x * (x-y) := by nlinarith
    _ ≤ Real.exp B * (x-y) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) hd

/-- Original P and heat P after their own *extracted* P scalars; x,y
are their respective P-minus-A scalar corrections, not fitted P values. -/
theorem restore_error {x y B d f : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |Real.exp x*d - Real.exp y*f| ≤
      Real.exp B * (|d-f| + |f| * |x-y|) := by
  have he : Real.exp x*d - Real.exp y*f =
      Real.exp x*(d-f)+(Real.exp x-Real.exp y)*f := by ring
  rw [he]
  calc
    _ ≤ |Real.exp x*(d-f)| + |(Real.exp x-Real.exp y)*f| := abs_add_le _ _
    _ = Real.exp x* |d-f| + |Real.exp x-Real.exp y| * |f| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg x)]
    _ ≤ Real.exp B* |d-f| + (Real.exp B* |x-y|)* |f| := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (exp_gap hx hy) (abs_nonneg _))
    _ = _ := by ring

/-- Actual step: fixed-period physical P and A use their own family's A
subtraction. Heat has the proved finite modulus bound before subtraction.
No division by a P partition or independent fitted P normalization. -/
theorem physical_twist_error
    {ZP ZA HP HA w v x y B d f D E C : ℝ}
    (hd : d = Real.exp (-(w+x))*ZP)
    (hf : f = Real.exp (-(v+y))*HP)
    (hfinite : |HP| ≤ HA)
    (hx : x ≤ B) (hy : y ≤ B)
    (hterminal : |d-f| ≤ D) (hscalar : |x-y| ≤ E)
    (hcap : |f| ≤ C)
    (hA : |Real.exp (-w)*ZA - Real.exp (-v)*HA| ≤ D) :
    |Real.exp (-w)*ZP| ≤ Real.exp (-w)*ZA +
      D + Real.exp B*(D+C*E) := by
  have h1 : Real.exp x*d = Real.exp (-w)*ZP := by
    rw [hd,← mul_assoc,← Real.exp_add]
    congr 2
    ring
  have h2 : Real.exp y*f = Real.exp (-v)*HP := by
    rw [hf,← mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hR := restore_error hx hy (d:=d) (f:=f)
  rw [h1,h2] at hR
  have hr : |Real.exp (-w)*ZP - Real.exp (-v)*HP| ≤
      Real.exp B*(D+C*E) := by
    refine hR.trans ?_
    have hC : 0 ≤ C := (abs_nonneg f).trans hcap
    have hh : |f| * |x-y| ≤ C*E :=
      mul_le_mul hcap hscalar (abs_nonneg _) hC
    exact mul_le_mul_of_nonneg_left (add_le_add hterminal hh) (Real.exp_nonneg _)
  have hH : |Real.exp (-v)*HP| ≤ Real.exp (-v)*HA := by
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left hfinite (Real.exp_nonneg _)
  have hA' := (abs_le.mp hA).1
  have ht : |Real.exp (-w)*ZP| ≤
      |Real.exp (-w)*ZP - Real.exp (-v)*HP| + |Real.exp (-v)*HP| := by
    have h := abs_add_le (Real.exp (-w)*ZP - Real.exp (-v)*HP) (Real.exp (-v)*HP)
    rwa [sub_add_cancel] at h
  linarith
#print axioms ActualSameSubtraction432.exp_gap
#print axioms ActualSameSubtraction432.restore_error
#print axioms ActualSameSubtraction432.physical_twist_error
end ActualSameSubtraction432
