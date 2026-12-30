import XuGap.WardResolventNative

/-!
# The signed score has a strict quadratic remainder in a single slot
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardMassOrder

/-- A global upper bound up to the top of the score range. -/
theorem slot_exp {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    1 + x ≤ Real.exp (x - x^2 / 8) := by
  let t := (x - x^2 / 8) / 2
  have h : 0 ≤ 1 + t := by
    have := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ x + 1 by linarith)
    dsimp [t]
    nlinarith
  have hs : 0 ≤ (8 - x)^2 - 32 := by nlinarith
  calc
    1 + x ≤ (1 + t)^2 := by
      dsimp [t]
      nlinarith only [mul_nonneg (sq_nonneg x) hs]
    _ ≤ (Real.exp t)^2 := by
      exact pow_le_pow_left₀ h (by linarith [Real.add_one_le_exp t]) _
    _ = _ := by rw [pow_two, ← Real.exp_add, show t+t = x-x^2/8 by dsimp [t]; ring]

theorem slot_gain {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    (1+x) * Real.exp (-x) ≤ Real.exp (-(x^2)/8) := by
  calc
    _ ≤ Real.exp (x - x^2/8) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (slot_exp hl hu) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem slot_pair {x : ℝ} (hx : x^2 ≤ 1 / 2) :
    Real.exp (-(x^2)/8)^16 ≤ 1 - x^2 := by
  rw [← Real.exp_nat_mul, show (↑(16 : ℕ) : ℝ) * (-(x^2)/8) = -(2*x^2) by norm_num; ring,
    Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact (show 1 ≤ (1-x^2)*(1+2*x^2) by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2*x^2)]) (by linarith))

#print axioms XuGap.WardMassOrder.slot_exp
#print axioms XuGap.WardMassOrder.slot_gain
#print axioms XuGap.WardMassOrder.slot_pair

end XuGap.WardMassOrder
