import SeedJets.Trade

/-! A quarter of the real seed coefficient pays for every marked derivative through the chosen order. The remaining quarter uses the original effective coupling band. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology
variable {M x g₀ g r t c : ℝ} {β : ℂ} {p : Comparison}

theorem discount (b : Band p g₀ g r t β) (hc : 0 < c) (N : ℕ) (hN : 1 ≤ N) (n : ℕ) :
    Real.exp (N * (β.re*(c/(2*N))*t^2/2*n)) * Real.exp (-β.re*c*t^2*n/2) ≤
      Real.exp (-p.δ*c*(t/g)^2*n/4) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hg := b.coupling
  rw [← Real.exp_add,Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_right b.real (show 0 ≤ c*(t/g)^2*n by positivity)
  rw [show β.re*g^2*(c*(t/g)^2*n) = β.re*c*t^2*n by field_simp] at h
  rw [show (N:ℝ)*(β.re*(c/(2*N))*t^2/2*n) = β.re*c*t^2*n/4 by field_simp; ring]
  linarith only [h]

theorem discounts (p : Comparison) (N j q : ℕ) (hn : 1 ≤ N) (hc : 0 < c) (hM : 0 ≤ M) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      ∀ n : ℕ, price 4 j r * n * (KernelJets.expense N Complex.exp 0*M*(1/g)^q) ≤
        Real.exp (β.re*(c/(2*N))*t^2/2*n) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  exact charge_all p (mul_nonneg (zero_le_one.trans (KernelJets.expense_one _ _ _)) hM)
    q j (by positivity)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.discount
#print axioms XuGap.SeedJets.discounts
