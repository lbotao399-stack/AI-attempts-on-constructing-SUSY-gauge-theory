import TargetUniformOrder.Criterion
import TargetUniformOrder.Decay

/-! One polynomial envelope for frequencies, with constants depending on the period. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
  {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {k : ℕ} {l : Fin k → Paper.Field} {K : Set (Fin k → Space)}

def PolynomialReads (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)), IsCompact K → K ⊆ ordered k →
    ∃ p : ℕ, ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∃ b : Sites k → ℂ, (∀ y ∈ K, b y = 1) ∧
        ∀ ξ, ‖response c N a β Z l m n b ξ‖ ≤ B * weight p ξ

theorem weighted_of_polynomial (h : PolynomialReads c N a β Z) : Weighted c N a β Z := by
  intro k l K hK hO
  obtain ⟨p,hp⟩ := h k l K hK hO
  obtain ⟨q,hq⟩ := reciprocal_integrable (Frequency k)
  refine ⟨p+q,?_⟩
  filter_upwards [hp] with m hm
  obtain ⟨B,hB,hb⟩ := hm
  refine ⟨B * ∫ ξ : Frequency k, (weight q ξ)⁻¹,mul_nonneg hB ?_,?_⟩
  · exact integral_nonneg (fun _ => by unfold weight;positivity)
  filter_upwards [hb] with n hn
  obtain ⟨b,hb',h'⟩ := hn
  exact ⟨b,hb',polynomial_moment hq (response_continuous m n b) h'⟩

end
end TargetReconstruction.UniformOrder
