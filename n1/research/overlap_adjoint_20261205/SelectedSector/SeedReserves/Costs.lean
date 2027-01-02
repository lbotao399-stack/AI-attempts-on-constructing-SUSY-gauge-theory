import SeedReserves.Growth

/-! The very large threshold lies between the chart scale and any fixed comparison-box tolerance after the same delay. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology
variable {g₀ g r t σ M ε : ℝ} {β : ℂ}

theorem shrink (p : Comparison) (hM : 0 ≤ M) (n : ℕ) (he : 0 < ε) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      M*r^n*large g₀ ≤ ε := by
  filter_upwards [two_sides (M*2^n/ε) (2*n)] with g₀ h
  intro g r t β b
  have k := h.1
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ he,one_mul] at k
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ b.radius b.r_hi n) hM) (large_pos b.pos).le).trans ?_
  rwa [mul_pow,← pow_mul,← mul_assoc]

theorem square (p : Comparison) (hM : 0 ≤ M) (n : ℕ) (he : 0 < ε) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      M*r^n*(large g₀)^2 ≤ ε*t := by
  have hc := p.ct_pos
  filter_upwards [two_sides (M*2^n/(ε*p.ct)) (2*n)] with g₀ h
  intro g r t β b
  have k := h.2
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (mul_pos he hc)] at k
  have a := (le_mul_of_one_le_right (mul_pos hc b.pos).le
    (Real.one_le_exp (sq_nonneg _))).trans b.t_lo
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ b.radius b.r_hi n) hM) (sq_nonneg _)).trans ?_
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact k.trans (by linarith only [mul_le_mul_of_nonneg_left a he.le])

theorem unaffected (p : Comparison) (hM : 0 ≤ M) (he : 0 < ε) (hs : 0 < σ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      M*r^4*t*((r*large g₀)^2+Real.exp (-σ*r)) ≤ ε*t^2 := by
  filter_upwards [square p hM 6 (half_pos he),tail p hM 4 (half_pos he) hs] with g₀ h j
  intro g r t β b
  linarith only [mul_le_mul_of_nonneg_right (h b) b.size.le,
    mul_le_mul_of_nonneg_right (j b) b.size.le]

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.shrink
#print axioms XuGap.SeedReserves.square
#print axioms XuGap.SeedReserves.unaffected
