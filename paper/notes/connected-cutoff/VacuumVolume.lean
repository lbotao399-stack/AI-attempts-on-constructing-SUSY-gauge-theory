import VacuumTile

/-! # An extensive constant is detected by a single iterated vacuum limit -/
namespace Paper
open Filter
open scoped Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem extensive_constant_zero (W E : ℕ → ℝ) (b K : ℝ)
    (hW : ∀ R : ℕ, ((R:ℝ)+1)^3 ≤ W R)
    (hE : ∀ R : ℕ, |((R:ℝ)+1) * E R| ≤ ((R:ℝ)+1)^3*K)
    (h : ∀ᶠ R in atTop, |W R*b + E R| < 1) : b = 0 := by
  by_contra hb
  have hp : 0 < |b| := abs_pos.mpr hb
  obtain ⟨R,hr,hl⟩ := (h.and ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop ((1+K)/|b|)))).exists
  let r := (R:ℝ)+1
  have h1 : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  have h2 : 0 < r := zero_lt_one.trans_le h1
  have h3 : r ≤ r^3 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ (3:ℕ) by decide)
  have h4 : r^3 * (r * |b|) ≤ r^3 * (1 + K) := calc
    _ ≤ W R * (r * |b|) := mul_le_mul_of_nonneg_right (hW R) (by positivity)
    _ = |r * (W R*b + E R) - r * E R| := by
      rw [mul_add,add_sub_cancel_right,abs_mul,abs_mul,abs_of_pos h2,
        abs_of_nonneg ((pow_nonneg h2.le 3).trans (hW R))]
      ring
    _ ≤ |r * (W R*b + E R)| + |r * E R| := abs_sub _ _
    _ ≤ r^3 + r^3*K := by
      refine add_le_add ?_ (hE R)
      rw [abs_mul,abs_of_pos h2]
      exact (mul_le_of_le_one_right h2.le hr.le).trans h3
    _ = _ := by ring
  have hc := le_of_mul_le_mul_left h4 (pow_pos h2 3)
  exact (hc.not_gt ((div_lt_iff₀ hp).mp (lt_trans hl (lt_add_one (R:ℝ)))))

theorem vacuum_iterated_small (v : ℕ × ℕ → ℝ)
    (h : Tendsto v (atTop.curry atTop) (𝓝 0)) :
    ∀ᶠ R in atTop, ∀ᶠ S in atTop, |v (R,S)| < 1 := by
  have he := h.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)
  change {r : ℕ × ℕ | v r ∈ Metric.ball (0:ℝ) 1} ∈ atTop.curry atTop at he
  rw [mem_curry_iff] at he
  simpa only [Set.mem_setOf_eq,Metric.mem_ball,Real.dist_eq,sub_zero] using he

end
end Paper
