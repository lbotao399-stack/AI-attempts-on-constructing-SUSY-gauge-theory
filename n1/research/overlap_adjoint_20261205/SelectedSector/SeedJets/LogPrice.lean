import SeedJets.Card

/-! Pay the fixed inverse powers of the real stage coupling and the localization logarithm with the same uniform initial delay. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology
variable {M x g₀ g r t c : ℝ} {β : ℂ} {p : Comparison}

theorem exponential (hM : 0 ≤ M) (n q : ℕ) (hx : 1 ≤ x)
    (hg : 0 < g) (h : 1+Real.log (1/g) ≤ x) :
    M*x^n*(1/g)^q ≤ Real.exp ((M+n+q)*x^9) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have h₁ : M ≤ Real.exp (M*x) :=
    (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans
      (Real.exp_le_exp.mpr (le_mul_of_one_le_right hM hx)))
  have h₂ : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h₃ : 1/g ≤ Real.exp x := (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
  refine (mul_le_mul (mul_le_mul h₁ (pow_le_pow_left₀ hx'.le h₂ n) (by positivity)
    (by positivity)) (pow_le_pow_left₀ (by positivity) h₃ q) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide)) (by positivity)

theorem powers (p : Comparison) (hM : 0 ≤ M) (n q : ℕ) (hc : 0 < c) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      M*(Real.log ((g₀^2)⁻¹))^n*(1/g)^q ≤ Real.exp (β.re*c*t^2/2) := by
  filter_upwards [log_cost p,logs.eventually (eventually_ge_atTop 1),
    auxiliary p (M+n+q) hc] with g₀ hl hx ha
  intro g r t β b
  exact (exponential hM n q hx b.coupling (hl b)).trans (Real.exp_le_exp.mpr (ha b))

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.exponential
#print axioms XuGap.SeedJets.powers
