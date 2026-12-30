import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A one-sided quadratic bound for a log likelihood increment

Only the negative part of the response will need a ceiling.
-/

noncomputable section
open Set
namespace XuGap.WardResolvent

def remainder (y : ℝ) := Real.exp y - 1 - y
def excess (a y : ℝ) := remainder y - (Real.exp a / 2) * y^2

theorem remainder_nonneg (y : ℝ) : 0 ≤ remainder y := by
  unfold remainder
  linarith [Real.add_one_le_exp y]

theorem excess_zero (a : ℝ) : excess a 0 = 0 := by
  simp [excess,remainder]

theorem excess_deriv (a y : ℝ) :
    HasDerivAt (excess a) (Real.exp y - 1 - Real.exp a * y) y := by
  have h := ((Real.hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id' y)
  convert h.sub (((hasDerivAt_id' y).pow 2).const_mul (Real.exp a / 2)) using 1
  norm_num
  ring

theorem one_sided {a y : ℝ} (ha : 0 ≤ a) (hy : y ≤ a) :
    remainder y ≤ (Real.exp a / 2) * y^2 := by
  have hd : Differentiable ℝ (excess a) := fun x => (excess_deriv a x).differentiableAt
  rw [← sub_nonpos]
  change excess a y ≤ 0
  rcases le_total y 0 with hl | hr
  · have hm : MonotoneOn (excess a) (Icc y 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
        hd.continuous.continuousOn hd.differentiableOn ?_
      intro x hx
      have he : x ∈ Icc y (0:ℝ) := interior_subset hx
      rw [(excess_deriv a x).deriv]
      have h := mul_le_mul_of_nonpos_right (Real.one_le_exp_iff.mpr ha) he.2
      linarith [Real.add_one_le_exp x]
    exact (hm (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl).trans_eq (excess_zero a)
  have hm : AntitoneOn (excess a) (Icc 0 y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
      hd.continuous.continuousOn hd.differentiableOn ?_
    intro x hx
    have he : x ∈ Icc (0:ℝ) y := interior_subset hx
    rw [(excess_deriv a x).deriv]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (he.2.trans hy)) he.1]
  exact (hm (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr).trans_eq (excess_zero a)

#print axioms XuGap.WardResolvent.remainder
#print axioms XuGap.WardResolvent.excess
#print axioms XuGap.WardResolvent.remainder_nonneg
#print axioms XuGap.WardResolvent.excess_zero
#print axioms XuGap.WardResolvent.excess_deriv
#print axioms XuGap.WardResolvent.one_sided

end XuGap.WardResolvent
