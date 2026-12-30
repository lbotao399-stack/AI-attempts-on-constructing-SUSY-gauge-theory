import XuGap.WardImbalanceExponents

/-!
# Small loss bounds the scalar combination in the reverse direction
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

theorem log_reverse {c w D : ℝ} (hc : 1/2 ≤ c) (hu : c ≤ 1)
    (h : c^2 ≤ Real.exp (-4*w+2*D)) :
    4*w ≤ 2*D + 8*(1-c) := by
  have he : (1+(4*w-2*D))*c^2 ≤ 1 := by
    have hx : 1+(4*w-2*D) ≤ Real.exp (4*w-2*D) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (4*w-2*D)).le
    rw [← Real.exp_add,show 4*w-2*D+(-4*w+2*D) = 0 by ring,Real.exp_zero] at hh
    exact (mul_le_mul_of_nonneg_right hx (sq_nonneg c)).trans hh
  have hy : (1/4:ℝ) ≤ c^2 := by nlinarith
  by_cases hx : 0 ≤ 4*w-2*D
  · linarith only [he,mul_le_mul_of_nonneg_left hy hx,sq_nonneg (1-c)]
  linarith only [hu,hx]

theorem ratio_reverse {c u W K H : ℝ} (hu : 0 < u)
    (hc : 1/2 ≤ c) (hx : c ≤ 1)
    (hb : 1-c ≤ u*H) (hc' : c^2 ≤ Real.exp (-4*u*W+2*(u*K))) :
    W ≤ K/2+2*H := by
  have h := log_reverse (w := u*W) (D := u*K) hc hx (by rw [← mul_assoc]; exact hc')
  apply le_of_mul_le_mul_left _ hu
  linarith only [h,hb]

#print axioms XuGap.WardImbalance.log_reverse
#print axioms XuGap.WardImbalance.ratio_reverse

end XuGap.WardImbalance
