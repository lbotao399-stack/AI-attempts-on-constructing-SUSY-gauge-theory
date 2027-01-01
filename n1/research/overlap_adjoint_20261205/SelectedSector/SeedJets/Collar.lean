import SeedJets.ProfilePrice

/-! The normalization is the original chart density at zero. A single post-L delay includes the injective-chart collar and the entire owner payment. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology
variable {g₀ g r t c : ℝ} {β : ℂ}

def standard (s : Choices) : Choices :=
  { s with j := HeldChart.density 0, haar := HeldChart.density_pos 0 }

structure Ready (l : ℕ) (s : Choices) (J T : Type) [Fintype J] [Fintype T]
    (g₀ g r t c : ℝ) (β : ℂ) : Prop where
  pay : Paid (rates l (standard s) J T) g₀ g r t β
  small : t ≤ 1
  collar : 2*c*t < width

theorem ready (p : Comparison) (l : ℕ) (s : Choices) (J T : Type) [Fintype J] [Fintype T]
    (hc : 0 < c) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      Ready l s J T g₀ g r t c β := by
  filter_upwards [delay p l (standard s) J T,cubic p zero_le_one 0 zero_lt_one,
    cubic p (show 0 ≤ 2*c by positivity) 0 (half_pos width_pos)] with g₀ h u v
  intro g r t β b
  refine ⟨h b,by simpa using u b,?_⟩
  exact lt_of_le_of_lt (by simpa using v b : 2*c*t ≤ width/2) (half_lt_self width_pos)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.standard
#print axioms XuGap.SeedJets.Ready
#print axioms XuGap.SeedJets.ready
