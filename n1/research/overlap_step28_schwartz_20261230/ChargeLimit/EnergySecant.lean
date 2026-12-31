import ChargeLimit.FlowCharacter

/-! A one-sided support-line estimate for the heat correlation.
Only dyadic midpoint inequalities and a derivative at the chosen
positive time are needed. The endpoint may be prescribed separately. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Heat

theorem energy_secant {g : ℝ → ℝ} {t b e : ℝ} (ht : 0 < t)
    (hb : 2 * g (t/2) ≤ b + g t)
    (hm : ∀ r, 0 < r → r < t → 2 * g (t-r/2) ≤ g (t-r) + g t)
    (hd : HasDerivAt g (-e) t) : t * e ≤ b - g t := by
  let r (n : ℕ) := t/2 * (1/2:ℝ)^n
  have hp (n) : 0 < r n := by unfold r; positivity
  have hh (n) : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
  have hl (n) : r n < t := by
    induction n with
    | zero => simpa [r] using half_lt_self ht
    | succ n ih => rw [hh]; linarith
  have hc (n) : t * (g (t - r n) - g t) ≤ (b - g t) * r n := by
    induction n with
    | zero =>
      rw [show r 0 = t/2 by simp [r],show t - t/2 = t/2 by ring]
      linarith only [mul_le_mul_of_nonneg_left hb ht.le]
    | succ n ih =>
      rw [hh]
      linarith only [ih,mul_le_mul_of_nonneg_left (hm _ (hp n) (hl n)) ht.le]
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (t/2)
  have hn : Tendsto (fun n => -r n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr.neg,
      Eventually.of_forall fun n => (neg_lt_zero.mpr (hp n)).ne⟩
  have he := (hd.tendsto_slope_zero.comp hn).neg.const_mul t
  rw [neg_neg] at he
  apply le_of_tendsto he
  filter_upwards with n
  change t * -((-r n)⁻¹ • (g (t + -r n) - g t)) ≤ _
  rw [smul_eq_mul,inv_neg,neg_mul,neg_neg,← sub_eq_add_neg,inv_mul_eq_div,← mul_div_assoc]
  exact (div_le_iff₀ (hp n)).mpr (hc n)

end ChargeLimit.Heat
