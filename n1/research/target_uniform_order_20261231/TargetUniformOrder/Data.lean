import TargetUniformOrder.Polynomial
import TargetUniformOrder.Physical

/-! Scalar input at fixed compact ordered windows, with no test-dependent limit data. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

structure Path (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop where
  cutoff : IsCutoff c
  positive : ∀ m n, 0 < a m n
  spacing : ∀ m, Tendsto (a m) atTop (𝓝 0)
  coupling : ∀ m, Tendsto (β m) atTop atTop
  period : ∀ R : ℝ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, R ≤ (N m n : ℝ) * a m n
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0

def Scalar (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)), IsCompact K → K ⊆ ordered k →
    ∃ (b : ℕ → ℕ → Sites k → ℂ) (T : ℕ → Frequency k → ℂ) (D : Sites k → ℂ)
      (p q : ℕ) (C : ℝ),
      Integrable D ∧ (∀ y ∈ K, D y = density G j l y) ∧
      (∀ᵐ ξ, Tendsto (fun m => T m ξ) atTop (𝓝 (continuum D ξ))) ∧
      (∀ᶠ m in atTop, ∀ᵐ ξ, ‖T m ξ‖ ≤ C * weight q ξ) ∧
      ∀ᶠ m in atTop,
        (∀ᵐ ξ, Tendsto (fun n => response c N a β Z l m n (b m n) ξ) atTop (𝓝 (T m ξ))) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
          (∀ y ∈ K, b m n y = 1) ∧
          ∀ ξ, ‖response c N a β Z l m n (b m n) ξ‖ ≤ B * weight p ξ

theorem Scalar.polynomial (h : Scalar G j c N a β Z) : PolynomialReads c N a β Z := by
  intro k l K hK hO
  obtain ⟨b,T,D,p,q,C,_,_,_,_,hu⟩ := h k l K hK hO
  refine ⟨p,?_⟩
  filter_upwards [hu] with m hm
  obtain ⟨B,hB,h'⟩ := hm.2
  exact ⟨B,hB,h'.mono fun n hn => ⟨b m n,hn⟩⟩

end
end TargetReconstruction.UniformOrder
