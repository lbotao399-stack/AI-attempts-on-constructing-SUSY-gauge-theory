import XuGap.WardResolventRamp

/-!
# Uniform thresholds for physical rather than additive shifts

The price for slots near height one is of order v^(n+1) per slot.
A logarithmic Taylor estimate near zero is unnecessary.
-/

noncomputable section
namespace XuGap.WardResolvent

variable (n : ℕ) {t a : ℝ}

theorem split_power (ha : 0 ≤ a) (hb : a ≤ 1) :
    (1/2:ℝ)^(n+1) ≤ a^(n+1) + (1-a)^(n+1) := by
  rcases le_total (1/2:ℝ) a with h | h
  · exact (pow_le_pow_left₀ (by norm_num) h _).trans
      (le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr hb) _))
  exact (pow_le_pow_left₀ (by norm_num) (show (1/2:ℝ) ≤ 1-a by linarith) _).trans
    (le_add_of_nonneg_left (pow_nonneg ha _))

theorem rising_bounds (ht : 0 < t) (ha : 0 ≤ a) (hb : a ≤ 1) :
    a^(n+1) + shrink n ^ (2*(n+1)) * (rising (mix t) a)^(n+1) ≤
        compensated n a (rising (mix t) a) ∧
      compensated n a (rising (mix t) a) ≤ a^(n+1) + mix t ^ (n+1) := by
  rcases hb.eq_or_lt with h | h
  · subst a
    have hz : series n 0 = 0 := by simp [series]
    simp only [rising,sub_self,mul_zero,compensated,zero_pow (Nat.succ_ne_zero n),
      add_zero,zero_div,hz,neg_zero,Real.exp_zero,mul_one]
    constructor
    · exact le_rfl
    exact le_add_of_nonneg_right (pow_nonneg (mix_pos ht).le _)
  have hp : 0 < rising (mix t) a := mul_pos (mix_pos ht) (sub_pos.mpr h)
  have r := pair_bounds n ha hp
  exact ⟨r.1, r.2.trans (by
    gcongr
    exact mul_le_of_le_one_right (mix_pos ht).le (sub_le_self _ ha))⟩

theorem scalar_physical (ht : 0 < t) (ha : 0 ≤ a) (hb : a ≤ 1) :
    a^(n+1) + bottom n t ^ (2*(n+1)) ≤
      (1+toll n t) * compensated n a (rising (mix t) a) ∧
    compensated n a (rising (mix t) a) ≤ a^(n+1) + top t ^ (2*(n+1)) := by
  have h := rising_bounds n ht ha hb
  rw [pow_mul (top t),top_sq ht]
  refine ⟨?_,h.2⟩
  rw [retain_bottom n ht]
  have hk := toll_nonneg n t
  have h₁ := mul_le_mul_of_nonneg_left (split_power n ha hb) hk
  rw [rising, mul_pow,← mul_assoc,← toll] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ 1+toll n t))
  nlinarith only [h₁, mul_nonneg (sq_nonneg (toll n t)) (pow_nonneg (sub_nonneg.mpr hb) (n+1))]

#print axioms XuGap.WardResolvent.split_power
#print axioms XuGap.WardResolvent.rising_bounds
#print axioms XuGap.WardResolvent.scalar_physical

end XuGap.WardResolvent
