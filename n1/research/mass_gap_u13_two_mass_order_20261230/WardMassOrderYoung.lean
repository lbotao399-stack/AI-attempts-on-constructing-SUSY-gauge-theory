import XuGap.WardMassOrderSlot

/-!
# Sharp eighth-power interpolation by three squares
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardMassOrder

theorem eighth (a b : ℝ) : 8*b^7*a ≤ 7*b^8 + a^8 := by
  nlinarith only [sq_nonneg (a^4 - b^4), sq_nonneg (a^2*b^2-b^4),
    sq_nonneg (a*b^3-b^4)]

theorem young {f d w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) (hf : f^8 ≤ d^7*w)
    (z : ℝ) : 8*z^7*f ≤ 7*z^8*d + w := by
  rcases hd.eq_or_lt with h | h
  · subst d
    have hc : f^8 ≤ 0 := by simpa using hf
    have he : f = 0 := by
      by_contra he
      exact not_le.mpr (pow_pos (abs_pos.mpr he) 8) (by simpa [← abs_pow] using
        (show |f^8| ≤ 0 by rw [abs_of_nonneg (by positivity)]; exact hc))
    simp [he,hw]
  apply le_of_mul_le_mul_left _ (pow_pos h 7)
  calc
    _ = 8*(z*d)^7*f := by ring
    _ ≤ 7*(z*d)^8 + f^8 := eighth _ _
    _ ≤ 7*(z*d)^8 + d^7*w := by gcongr
    _ = _ := by ring

theorem optimize {f d w : ℝ} (hd : 0 < d)
    (h : ∀ z : ℝ, 8*z^7*f ≤ 7*z^8*d + w) : f^8 ≤ d^7*w := by
  let z := f/d
  have hz : f = z*d := (div_mul_cancel₀ _ hd.ne').symm
  have he := h z
  rw [hz] at he ⊢
  have hu : z^8*d ≤ w := by nlinarith only [he]
  rw [mul_pow,show d^8 = d*d^7 by ring,← mul_assoc,mul_comm (z^8*d)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

#print axioms XuGap.WardMassOrder.eighth
#print axioms XuGap.WardMassOrder.young
#print axioms XuGap.WardMassOrder.optimize

end XuGap.WardMassOrder
