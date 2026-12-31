import ChargeLimit.ScalarChoice

/-! Above the boundary, one extra power of the fugacity suffices.
This also treats polynomials with any number of exact zero modes. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

lemma Positive.tail (hp : Positive p) (hx : 0 ≤ x) (hl : x ≤ 1) (q : ℕ) :
    p.eval x ≤ low p x q + x^q * p.eval 1 := by
  let n := p.natDegree + 1
  have he : ∀ y, p.eval y = low p y (q+n) := eval_eq_sum_range' (by unfold n; omega)
  rw [he x,he 1]
  simp only [low,Finset.sum_range_add]
  rw [mul_add]
  have hn := mul_nonneg (pow_nonneg hx q) (hp.low_nonneg zero_le_one q)
  refine add_le_add (le_refl _) (le_trans ?_ (le_add_of_nonneg_left hn))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_add,one_pow,mul_one,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hp _) (pow_le_one₀ hx hl)) (pow_nonneg hx _)

lemma Positive.at_small (hp : Positive p) {b : ℝ}
    (h : ∀ x ∈ Set.Ioc (0:ℝ) 1, x^q*b ≤ p.eval x)
    (he : cap q * low p 1 (q+2) < b) :
    ∃ x ∈ Set.Ioc (0:ℝ) 1, p.eval x ≤ 2 * low p x q := by
  have hv := hp.eval_nonneg zero_le_one
  have ep : 0 < b - 2*low p 1 (q+2) := sub_pos.mpr
    ((mul_le_mul_of_nonneg_right (cap_two q) (hp.low_nonneg zero_le_one _)).trans_lt he)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min zero_lt_one
    (div_pos ep (show 0 < 2*(p.eval 1+1) by positivity)))
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hx'
  have hr' := (lt_div_iff₀ (by positivity)).mp hr
  refine ⟨x,⟨hx,hl.le⟩,?_⟩
  have ht := hp.tail hx.le hl.le (q+2)
  have hs := hp.band_le hx.le hl.le q
  rw [band] at hs
  have hm : 2*low p 1 (q+2) + 2*x^2*p.eval 1 ≤ b := by
    have := mul_le_mul_of_nonneg_right (show x^2 ≤ x by nlinarith) hv
    linarith
  rw [pow_add] at ht
  linarith only [h x ⟨hx,hl.le⟩,ht,hs,mul_le_mul_of_nonneg_left hm (pow_nonneg hx.le q)]

end ChargeLimit.ScalarMass
