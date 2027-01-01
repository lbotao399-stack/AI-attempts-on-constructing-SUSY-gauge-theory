import SeedAnnulus.Halo

/-! The native relaxed selector has at most the stated numerical range after the original coupling delay. The global chord bound is exactly two. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology ActualNativeCurvatureChord851
variable {s t d r : ℝ}

theorem selector_delay (p : Comparison) (hs : 0 < s) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      s*Real.log (2/t) ≤ r := by
  filter_upwards [logs.eventually (eventually_ge_atTop (2*Real.log (2/p.ct))),
    logs.eventually (eventually_ge_atTop (2*s))] with g₀ hx hy
  intro g r t β b
  let x := Real.log ((g₀^2)⁻¹)
  change 2*Real.log (2/p.ct) ≤ x at hx
  change 2*s ≤ x at hy
  have h0 := p.ct_pos
  have h1 := b.pos
  have hm : p.ct*g₀ ≤ t :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (sq_nonneg _))).trans b.t_lo
  have h₂ := Real.log_le_log (mul_pos h0 h1) hm
  rw [Real.log_mul h0.ne' h1.ne'] at h₂
  have e : x = -(2*Real.log g₀) := by unfold x; rw [Real.log_inv,Real.log_pow]; norm_num
  have h : Real.log (2/t) ≤ x := by
    rw [Real.log_div (by norm_num) b.size.ne']
    rw [Real.log_div (by norm_num) h0.ne'] at hx
    linarith only [hx,h₂,e]
  refine (mul_le_mul_of_nonneg_left h hs.le).trans (le_trans ?_ b.r_lo)
  change s*x ≤ x^2/2
  nlinarith

theorem short {U : ActualFiniteSU2OverlapU01.SU2}
    (ht : 0 < t) (hs : 0 < s) (hr : s*Real.log (2/t) ≤ r)
    (h : t*Real.exp (d/s) < chord U) : d ≤ r := by
  have he := h.trans_le (TreeSlice.diameter U)
  rw [mul_comm,← lt_div_iff₀ ht,← Real.lt_log_iff_exp_lt (by positivity),
    div_lt_iff₀ hs,mul_comm _ s] at he
  exact he.le.trans hr

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.selector_delay
#print axioms XuGap.SeedAnnulus.short
