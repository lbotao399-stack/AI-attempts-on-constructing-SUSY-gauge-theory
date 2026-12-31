import TargetUniformOrder.Read
import TargetUniformOrder.Moment
import TargetUniformOrder.Limit

/-! One scalar weighted integral per finite lattice. Its bound may grow arbitrarily with the period. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
  {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {k : ℕ} {l : Fin k → Paper.Field} {K : Set (Fin k → Space)}

def Weighted (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)), IsCompact K → K ⊆ ordered k →
    ∃ p : ℕ, ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∃ b : Sites k → ℂ, (∀ y ∈ K, b y = 1) ∧ Moment p (response c N a β Z l m n b) B

theorem weighted_periods (W : Weighted c N a β Z) : PeriodBounds c N a β Z := by
  intro k l K hK hO
  obtain ⟨p,hp⟩ := W k l K hK hO
  obtain ⟨s,C,hC,hs⟩ := pull (chart (Sites k)) p
  refine ⟨s,?_⟩
  filter_upwards [hp] with m hm
  obtain ⟨B,hB,h⟩ := hm
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨b,hb,hd⟩ := hn
  intro f hf
  rw [lattice_read m n hb f hf,mul_assoc]
  exact moment_bound hd (mul_nonneg hC (apply_nonneg _ _)) (hs f)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V}

theorem weighted_limit (P : Preparation G j c N a β Z) (W : Weighted c N a β Z) :
    LatticeLimit G j c N a β Z :=
  assemble P (weighted_periods W)

end
end TargetReconstruction.UniformOrder
