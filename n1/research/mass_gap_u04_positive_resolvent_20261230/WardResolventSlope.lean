import XuGap.WardResolventSeries
import Mathlib.Tactic.LinearCombination

/-!
# The scalar comparison has at most one change of slope
-/

noncomputable section
namespace XuGap.WardResolvent

def test (n : ℕ) (c x : ℝ) :=
  ((1-x)^(n+1) + c*x^(n+1)) * Real.exp (((n:ℝ)+1) * series n x)

def slope (n : ℕ) (c x : ℝ) :=
  c * geometric (n+1) x - (1-x)^n

theorem slope_order (n : ℕ) {c x y : ℝ} (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    slope n c x ≤ slope n c y := by
  exact sub_le_sub (mul_le_mul_of_nonneg_left (geometric_mono _ hx hxy) hc)
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem test_deriv (n : ℕ) (c x : ℝ) :
    HasDerivAt (test n c)
      ((((n:ℝ)+1) * Real.exp (((n:ℝ)+1) * series n x) * x^n) * slope n c x) x := by
  have h₁ := (((hasDerivAt_id' x).const_sub 1).pow (n+1)).add
    (((hasDerivAt_id' x).pow (n+1)).const_mul c)
  have h₂ := ((series_deriv n x).const_mul ((n:ℝ)+1)).exp
  convert h₁.mul h₂ using 1
  simp only [slope, geometric_step, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  linear_combination ((n:ℝ)+1) * Real.exp (((n:ℝ)+1) * series n x) * (1-x)^n *
    (telescope n x)

theorem test_diff (n : ℕ) (c : ℝ) :
    Differentiable ℝ (test n c) := fun x => (test_deriv n c x).differentiableAt

theorem test_deriv_ge (n : ℕ) {c x : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ slope n c x) :
    0 ≤ deriv (test n c) x := by
  rw [(test_deriv n c x).deriv]
  positivity

theorem test_deriv_le (n : ℕ) {c x : ℝ} (hx : 0 ≤ x) (hs : slope n c x ≤ 0) :
    deriv (test n c) x ≤ 0 := by
  rw [(test_deriv n c x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hs

#print axioms XuGap.WardResolvent.test
#print axioms XuGap.WardResolvent.slope
#print axioms XuGap.WardResolvent.slope_order
#print axioms XuGap.WardResolvent.test_deriv
#print axioms XuGap.WardResolvent.test_diff
#print axioms XuGap.WardResolvent.test_deriv_ge
#print axioms XuGap.WardResolvent.test_deriv_le

end XuGap.WardResolvent
