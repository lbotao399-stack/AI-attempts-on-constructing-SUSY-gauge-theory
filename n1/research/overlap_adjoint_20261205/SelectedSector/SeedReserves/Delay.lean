import SeedReserves.Costs

/-! One scale decision for the true work on affected anchors, sharing of third-range flags and the entire complementary unaffected set. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology
variable {g₀ g r t σ M ε : ℝ} {β : ℂ}

variable {K P a c W B δ : ℝ} {J : ℕ}

structure Late (r t u σ W B δ K P a c : ℝ) (J : ℕ) : Prop where
  radius : 3 ≤ r
  fine : t ≤ u
  noise : 2*(W*t) ≤ u
  chart : r*u ≤ 1
  box : B*u ≤ δ
  affected : (P+12*c*J)*r^4*t ≤ a*u
  unaffected : K*r^4*t*((r*u)^2+Real.exp (-σ*r)) ≤ c*t^2

theorem late (p : Comparison) (J : ℕ) (hs : 0 < σ) (hw : 0 < W) (hb : 0 ≤ B)
    (hδ : 0 < δ) (hk : 0 ≤ K) (hp : 0 ≤ P) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      Late r t (large g₀) σ W B δ K P a c J := by
  filter_upwards [logs.eventually (eventually_ge_atTop 3),ratio p zero_le_one 0 zero_lt_one,
    ratio p (show 0 ≤ 2*W by positivity) 0 zero_lt_one,shrink p zero_le_one 1 zero_lt_one,
    shrink p hb 0 hδ,ratio p (show 0 ≤ P+12*c*J by positivity) 4 ha,
    unaffected p hk hc hs] with g₀ hx hf hn hu hb' hp' hc'
  intro g r t β b
  change 3 ≤ Real.log ((g₀^2)⁻¹) at hx
  exact ⟨le_trans (by nlinarith) b.r_lo,by simpa using hf b,by simpa [mul_assoc] using hn b,
    by simpa using hu b,by simpa using hb' b,hp' b,hc' b⟩

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.Late
#print axioms XuGap.SeedReserves.late
