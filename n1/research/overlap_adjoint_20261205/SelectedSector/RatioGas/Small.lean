import RatioGas.Control

/-! The fourth power from one ball is absorbed in the window decay, uniformly in the period. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open Filter Topology
def allowance (σ K : ℝ) (r : ℕ) := Real.exp (2+8*K) * Real.exp (-(σ/200)*r)

theorem positive_allowance (σ K : ℝ) (r : ℕ) : 0 < allowance σ K r :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem small {σ : ℝ} (hσ : 0 < σ) (K : ℝ) :
    ∀ᶠ r : ℕ in atTop, volume r*allowance σ K r ≤ 1/2 := by
  have w := (PhysicalWindows.moment_sum (by positivity : 0 < σ/200) 4).mul_left
    (2^4 * Real.exp (2+8*K))
  filter_upwards [w.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with r h
  refine le_trans ?_ h.le
  unfold volume allowance
  calc
    _ ≤ (2*((r:ℝ)+1))^4 * (Real.exp (2+8*K) * Real.exp (-(σ/200)*r)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by ring

theorem band {σ : ℝ} (hσ : 0 < σ) (K : ℝ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ r : ℕ, (Real.log ((g₀^2)⁻¹))^2/2 ≤ r →
      volume r * allowance σ K r ≤ 1/2 := by
  obtain ⟨n,h⟩ := eventually_atTop.mp (small hσ K)
  filter_upwards [RatioWords.radii hσ n] with g₀ b
  intro r hr
  exact h _ (by exact_mod_cast (b r hr).1)

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.allowance
#print axioms XuGap.RatioGas.positive_allowance
#print axioms XuGap.RatioGas.small
#print axioms XuGap.RatioGas.band
