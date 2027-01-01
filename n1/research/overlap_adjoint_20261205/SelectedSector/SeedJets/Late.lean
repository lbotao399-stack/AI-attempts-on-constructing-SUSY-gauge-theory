import SeedJets.Weaken

/-! The same delay works before selecting the period, the sample, the seed locations or the analytic order of any optional chain. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology
variable {M x g₀ g r t c : ℝ} {β : ℂ} {p : Comparison}

open KernelJets (expense)
variable {l N j q : ℕ} {s : Choices} {J T : Type} [Fintype J] [Fintype T]

structure Late (l : ℕ) (s : Choices) (J T : Type) [Fintype J] [Fintype T]
    (N j q : ℕ) (M g₀ g r t c : ℝ) (β : ℂ) : Prop extends Ready l s J T g₀ g r t c β where
  unit : g ≤ 1
  charge : ∀ n : ℕ, price 4 j r * n * (expense N Complex.exp 0*M*(1/g)^q) ≤
    Real.exp (β.re*(s.reserve/(2*N))*t^2/2*n)

theorem late (p : Comparison) (l : ℕ) (s : Choices) (J T : Type) [Fintype J] [Fintype T]
    (j q : ℕ) (hc : 0 < c) (hn : 1 ≤ N) (hM : 0 ≤ M) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      Late l s J T N j q M g₀ g r t c β := by
  have small := (eventually_lt_nhds (show (0:ℝ) < 1/p.Cg by have := p.Cg_pos; positivity)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [ready p l s J T hc,small,discounts p N j q hn s.reserve_pos hM] with g₀ hr hu hd
  intro g r t β b
  rw [lt_div_iff₀ p.Cg_pos,mul_comm] at hu
  exact ⟨hr b,b.g_hi.trans hu.le,hd b⟩

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.Late
#print axioms XuGap.SeedJets.late
