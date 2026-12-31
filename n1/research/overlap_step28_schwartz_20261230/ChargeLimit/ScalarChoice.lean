import ChargeLimit.ScalarBalance

/-! When the cumulative weight below the threshold is one half,
the two boundary coefficients carry a uniform fraction of the polynomial. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

def cap (q : ℕ) : ℝ := 4 * ((q:ℝ)+1)

lemma cap_pos (q : ℕ) : 0 < cap q := by unfold cap; positivity

lemma cap_two (q : ℕ) : 2 ≤ cap q := by unfold cap; linarith

lemma Positive.band_le (hp : Positive p) (hx : 0 ≤ x) (hl : x ≤ 1) (q : ℕ) :
    band p x q ≤ x^q * low p 1 (q+2) := by
  have h : p.coeff q + p.coeff (q+1) ≤ low p 1 (q+2) := by
    have u := hp.low_nonneg zero_le_one q
    rw [low_succ p _ (q+1),low_succ,one_pow,one_pow,mul_one,mul_one]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg hx _))
  rw [band_eq,pow_succ]
  have e := mul_le_of_le_one_right (mul_nonneg (hp (q+1)) (pow_nonneg hx q)) hl
  linarith only [e]

theorem Balanced.half (hp : Balanced p) (hx : 0 < x) (hl : x ≤ 1)
    (he : 2 * low p x q = p.eval x) :
    p.eval x ≤ x^q * (cap q * low p 1 (q+2)) := by
  have hv := hp.pos.eval_nonneg hx.le
  have hh : p.eval x ≤ cap q * band p x q := by
    rcases hv.eq_or_lt with hz|hv
    · rw [← hz]
      exact mul_nonneg (cap_pos q).le (hp.pos.band_nonneg hx.le _)
    apply le_of_mul_le_mul_left _ hv
    have hg := hp.balance hx.le q
    unfold cap
    rw [← he] at hg ⊢
    linarith only [hg]
  exact hh.trans ((mul_le_mul_of_nonneg_left (hp.pos.band_le hx.le hl q)
    (cap_pos _).le).trans_eq (mul_left_comm _ _ _))

end ChargeLimit.ScalarMass
