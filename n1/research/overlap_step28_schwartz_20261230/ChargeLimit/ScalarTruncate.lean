import ChargeLimit.ScalarTail

/-! A majorant at every positive mass implies a bound involving
only the first q+2 coefficients. The constant is independent of the degree. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

lemma continuous_low (p : ℝ[X]) (q : ℕ) : Continuous (fun x => low p x q) := by
  unfold low
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.pow _)

theorem Balanced.truncate (hp : Balanced p) {b : ℝ}
    (h : ∀ x ∈ Set.Ioc (0:ℝ) 1, x^q*b ≤ p.eval x) :
    b ≤ cap q * low p 1 (q+2) := by
  by_contra! e
  obtain ⟨x,hx,he⟩ := hp.pos.at_small h e
  let F (y : ℝ) := 2 * low p y q - p.eval y
  have hc : Continuous F :=
    (continuous_const.mul (continuous_low _ _)).sub p.continuous
  have ht : F 1 ≤ 0 := by
    have ha := h 1 ⟨zero_lt_one,le_rfl⟩
    rw [one_pow,one_mul] at ha
    unfold F
    refine sub_nonpos.mpr (le_trans ?_ (e.le.trans ha))
    exact mul_le_mul (cap_two q) (hp.pos.low_mono zero_le_one (by omega))
      (hp.pos.low_nonneg zero_le_one _) (cap_pos _).le
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hx.2 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F 1) (F x) from ⟨ht,sub_nonneg.mpr he⟩)
  have hv := lt_of_lt_of_le hx.1 hy.1
  have hz := hp.half hv hy.2 (sub_eq_zero.mp hy' : 2 * low p y q = p.eval y)
  exact e.not_ge (le_of_mul_le_mul_left ((h y ⟨hv,hy.2⟩).trans hz) (pow_pos hv _))

theorem Balanced.priced (hp : Balanced p) {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ Set.Ioc (0:ℝ) 1, x^q*b ≤ p.eval x * c) :
    b ≤ cap q * low p 1 (q+2) * c := by
  rcases hc.eq_or_lt with rfl|hc
  · simpa using h 1 ⟨zero_lt_one,le_rfl⟩
  apply (div_le_iff₀ hc).mp
  apply hp.truncate
  intro x hx
  rw [← mul_div_assoc,div_le_iff₀ hc]
  exact h x hx

end ChargeLimit.ScalarMass
