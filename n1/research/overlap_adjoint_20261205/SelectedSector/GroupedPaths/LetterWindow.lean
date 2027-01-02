import GroupedPaths.TransferFamily

/-! For width L the argument z below is its positive square root. The fine endpoint price and the pair price together suffice with the original letter weight growing as L to the fourth power. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

variable {z K t δ e w a b D : ℝ} (hz : 1 ≤ z) (hk : 1 ≤ K)
    (scale : t = K*z^2) (chart : SmallChart t δ)

include hz hk scale chart in
theorem fine_width : 40*δ*t^16 ≤ 1/z^3 := by
  have hp := zero_lt_one.trans_le hz
  have t2 : z^3 ≤ t^2 := by
    rw [scale, mul_pow, ← pow_mul]
    exact (pow_le_pow_right₀ hz (show 3 ≤ 2*2 by decide)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk))
  exact chart.fine.trans (one_div_le_one_div_of_le (by positivity) t2)

include hz hk scale chart in
theorem letter_window (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ D) (he : e ≤ D/z^3)
    (hw : 0 < w) (pay : 3*a*b*K^5 * (z^2)^8 ≤ w^2) :
    let u := (a*(D+1)+1)/z^3
    0 < u ∧ a * (e+40*δ*t^16) + (a * (3*t^5) * b)/(u*w^2) ≤ u := by
  intro u
  have tp := chart.pos
  have hp := zero_lt_one.trans_le hz
  have kp := zero_lt_one.trans_le hk
  have lo : 1/z^3 ≤ u := div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (by positivity)
  have pos : 0 < u := lt_of_lt_of_le (by positivity) lo
  have o := mul_le_mul_of_nonneg_left (add_le_add he (fine_width hz hk scale chart)) ha
  have q : (a * (3*t^5) * b)/(u*w^2) ≤ 1/z^3 := by
    rw [div_le_iff₀ (by positivity : 0 < u*w^2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul lo pay (by positivity) pos.le) (by positivity))
    rw [scale]
    exact le_of_eq (by field_simp)
  refine ⟨pos, (add_le_add o q).trans_eq ?_⟩
  unfold u
  ring

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.fine_width
#print axioms XuGap.GroupedPaths.letter_window
