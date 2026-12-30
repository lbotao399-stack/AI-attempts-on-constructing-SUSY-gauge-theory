import XuGap.WardResolventSlope

/-!
# Exact comparison on the closed unit interval
-/

noncomputable section
open Set
namespace XuGap.WardResolvent

def shrink (n : ℕ) := Real.exp (-(series n 1 / 2))

theorem shrink_pos (n : ℕ) : 0 < shrink n := Real.exp_pos _

theorem shrink_le (n : ℕ) : shrink n ≤ 1 := by
  rw [shrink, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (series_ge n zero_le_one) (by norm_num))

theorem test_start (n : ℕ) (c : ℝ) : test n c 0 = 1 := by
  simp [test,series]

theorem test_end (n : ℕ) :
    test n ((shrink n)^(2*(n+1))) 1 = 1 := by
  simp only [test, shrink, sub_self, zero_pow (Nat.succ_ne_zero n), zero_add,
    one_pow, mul_one, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
  push_cast
  ring

theorem test_upper (n : ℕ) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    test n ((shrink n)^(2*(n+1))) x ≤ 1 := by
  let c := (shrink n)^(2*(n+1))
  have hc : 0 ≤ c := pow_nonneg (shrink_pos n).le _
  rcases le_total (slope n c x) 0 with hl | hr
  · have hd : AntitoneOn (test n c) (Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
        (test_diff n c).continuous.continuousOn (test_diff n c).differentiableOn ?_
      intro y hy
      have e : y ∈ Icc 0 x := interior_subset hy
      exact test_deriv_le n e.1 ((slope_order n hc e.1 e.2 h.2).trans hl)
    exact (hd (left_mem_Icc.mpr h.1) (right_mem_Icc.mpr h.1) h.1).trans_eq
      (test_start n c)
  · have hd : MonotoneOn (test n c) (Icc x 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
        (test_diff n c).continuous.continuousOn (test_diff n c).differentiableOn ?_
      intro y hy
      have e : y ∈ Icc x 1 := interior_subset hy
      exact test_deriv_ge n (h.1.trans e.1) (hr.trans (slope_order n hc h.1 e.1 e.2))
    exact (hd (left_mem_Icc.mpr h.2) (right_mem_Icc.mpr h.2) h.2).trans_eq (test_end n)

theorem test_lower (n : ℕ) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    1 ≤ test n 1 x := by
  have hd : MonotoneOn (test n 1) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (test_diff n 1).continuous.continuousOn (test_diff n 1).differentiableOn ?_
    intro y hy
    have e : y ∈ Icc (0:ℝ) 1 := interior_subset hy
    apply test_deriv_ge n e.1
    rw [slope,one_mul,sub_nonneg]
    exact (pow_le_one₀ (sub_nonneg.mpr e.2) (sub_le_self 1 e.1)).trans (geometric_one n e.1)
  exact (test_start n 1).symm.trans_le (hd (left_mem_Icc.mpr zero_le_one) h h.1)

#print axioms XuGap.WardResolvent.shrink
#print axioms XuGap.WardResolvent.shrink_pos
#print axioms XuGap.WardResolvent.shrink_le
#print axioms XuGap.WardResolvent.test_start
#print axioms XuGap.WardResolvent.test_end
#print axioms XuGap.WardResolvent.test_upper
#print axioms XuGap.WardResolvent.test_lower

end XuGap.WardResolvent
