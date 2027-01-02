import TargetThinRank.Registry
import TargetThinNull.Sparse

/-! The physical rank, the moving null spaces and the convergence of their directions are all outputs. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : X.R →ₗ[ℂ] V} {σ : V → X.R} {o : Ops V}
  {S' : ℕ → Word V → ℂ} {W' : Word V → ℂ} {P' : Word V → Prop} {L' : List (Word V)}

def rawSparse (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R)
    (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (W₀ : Word X.R → ℂ) (G : ℕ → Set V) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ G k, ∀ (f : Test) (U : Set Space), HasCompactSupport f →
    IsOpen U → IsCompact (closure U) → above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, usable G U w) →
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B)
      (_ : FiniteDimensional ℂ B) (I : Type) (_ : Fintype I)
      (a u : I → B) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : FiniteDimensional ℂ E) (P₀ : E →ₗ[ℂ] B)
      (I₁ : Type) (t : I₁ → Experiment X.R E)
      (J J₀ : Type) (_ : Fintype J₀) (b : Module.Basis J₀ ℂ E)
      (ρ : ℕ → E ≃ₗ[ℂ] E) (D : ℕ → J → Block I₁) (F₀ : J → E →L[ℂ] ℂ)
      (ν : ℕ) (C₁ U₁ : ℕ × ℕ → Fin ν → E) (P₁ : ℕ × ℕ → Fin ν → E →L[ℂ] ℂ)
      (L₁ : ℕ × ℕ → E ≃L[ℂ] E) (B₁ : ℝ)
      (C A : ℝ) (x R : ℕ → ℝ),
    0 ≤ C ∧ 0 ≤ A ∧ growth x R ∧
    Submodule.span ℂ (Set.range a) ⊔ (common F₀).map P₀ = ⊤ ∧ (∀ i, u i - a i ∈ (common F₀).map P₀) ∧
    0 ≤ B₁ ∧ (∀ᶠ k' in stages, triangular (C₁ k') (P₁ k') B₁) ∧
    (∀ i, Tendsto (fun k' => C₁ k' i - U₁ k' i) stages (𝓝 0)) ∧
    onRows X c β φ ψ t L₁ U₁ B₁ ∧ short W₀ t ρ D b F₀ ∧
    Module.finrank ℂ (common F₀) = ν ∧
    ∀ δ : ℝ, 0 < δ → ∃ᶠ q in atTop, registered X c β φ ψ π σ S o T W' L (TargetThinQuotient.lower G k U)
      v f u P₀ t (ρ q) ((k : ℝ)/2) A (R q) (slow C (x q)) δ

end
end TargetThinRank

#print axioms TargetThinRank.rawSparse
