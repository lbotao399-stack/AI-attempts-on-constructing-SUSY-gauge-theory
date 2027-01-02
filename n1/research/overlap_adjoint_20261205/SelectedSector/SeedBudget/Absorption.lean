import SeedBudget.Annular

/-! Payment of all three ancillary rosters with the very same seed gain. The exponent per label can grow by three logarithms for the SU(2) frozen factor. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open Filter Topology
variable {g₀ g r t σ c M : ℝ} {β : ℂ}

theorem price_poly {x : ℝ} (h k : ℕ) (hx : 1 ≤ x) (hr : 0 ≤ r) (hu : r ≤ 2*x^2) :
    price h k r ≤ k*(h:ℝ)*(2001:ℝ)^4*x^8 := by
  unfold price
  rw [mul_assoc _ ((2001:ℝ)^4),show (2001:ℝ)^4*x^8 = (2001*x^2)^4 by ring]
  gcongr
  nlinarith

theorem one_cost {x y : ℝ} (h k : ℕ) (hx : 1 ≤ x) (hr : 0 ≤ r) (hu : r ≤ 2*x^2)
    (hy : 0 ≤ y) (hc : y ≤ M*x) :
    y*price h k r ≤ (M*(k*(h:ℝ)*2001^4))*x^9 := by
  refine (mul_le_mul hc (price_poly h k hx hr hu) (by unfold price; positivity) (hy.trans hc)).trans ?_
  exact le_of_eq (by ring)

theorem absorb (p : Comparison) (h f d a : ℕ) (hM : 0 ≤ M) (hc : 0 < c) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      (M+3*Real.log ((g₀^2)⁻¹))*price h f r + M*price h d r + M*price h a r ≤
      β.re*c*t^2/2 := by
  filter_upwards [logs.eventually (eventually_ge_atTop 1),auxiliary p
    ((M+3)*(f*(h:ℝ)*2001^4)+M*(d*(h:ℝ)*2001^4)+M*(a*(h:ℝ)*2001^4)) hc] with g₀ hx ha
  intro g r t β b
  change 1 ≤ Real.log ((g₀^2)⁻¹) at hx
  specialize ha b
  rw [add_mul,add_mul] at ha
  have hm := le_mul_of_one_le_right hM hx
  apply le_trans _ ha
  exact add_le_add (add_le_add (one_cost _ _ hx b.radius b.r_hi (by linarith) (by linarith))
    (one_cost _ _ hx b.radius b.r_hi hM hm)) (one_cost _ _ hx b.radius b.r_hi hM hm)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.price_poly
#print axioms XuGap.SeedBudget.one_cost
#print axioms XuGap.SeedBudget.absorb
