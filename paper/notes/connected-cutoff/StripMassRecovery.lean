import Paper.Step03

/-! # Returning a positive heat numerator to the original vacuum

The positive auxiliary mass is used on both laws. The multiplier in the
error estimate is the massive to massless ratio on the original law only.
An arbitrary nonnegative real offset in the comparison is free.
-/

namespace Paper.Reflection
open MeasureTheory
open scoped ComplexOrder
noncomputable section

theorem strip_mass_normalization {x y t : ℂ} {a b c ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 ≤ t) (he : ‖t-y‖ ≤ ε*b)
    {s : ℂ} (hs : 0 ≤ s) :
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - x/(c:ℂ)‖ ≤
      (a/c)*(ε + ‖y/(b:ℂ) + s - x/(a:ℂ)‖) := by
  have hac := (div_pos ha hc).le
  refine ⟨_,mul_nonneg (Complex.zero_le_real.mpr hac)
    (add_nonneg (div_nonneg ht (Complex.zero_le_real.mpr hb.le)) hs),?_⟩
  have hx : x/(c:ℂ) = ((a/c:ℝ):ℂ)*(x/(a:ℂ)) := by
    have hn := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [Complex.ofReal_div]
    field_simp
  rw [hx,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hac]
  apply mul_le_mul_of_nonneg_left _ hac
  rw [show t/(b:ℂ) + s - x/(a:ℂ) =
    (t-y)/(b:ℂ) + (y/(b:ℂ) + s - x/(a:ℂ)) by rw [sub_div]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hb.le]
  exact (div_le_iff₀ hb).mpr he

/-- A nonnegative reference on each diagonal controls its real part from below.
This conclusion needs no measurability of the heat observable on exceptional
diagonals. -/
theorem strip_diagonal_sign {x y : ℂ} {ε v : ℝ} (he : 0 ≤ ε) (hv : 0 ≤ v)
    (h : 0 ≤ y) (hd : ‖y - x‖ ≤ ε * v) :
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - x/(v:ℂ)‖ ≤ ε := by
  refine ⟨y / v,div_nonneg h (Complex.zero_le_real.mpr hv),?_⟩
  rcases hv.eq_or_lt with h0|hp
  · simp [← h0,he]
  rw [← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact (div_le_iff₀ hp).mpr hd

end
end Paper.Reflection
