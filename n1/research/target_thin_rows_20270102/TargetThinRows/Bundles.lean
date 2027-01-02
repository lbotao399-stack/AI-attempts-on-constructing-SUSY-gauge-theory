import TargetThinRows.Combined
import TargetThinRank.Inputs

/-! Use one physical ladder in place of the triangle, moving row error and composite lattice estimates of TargetThinRank.Inputs. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull TargetThinRank
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : X.R →ₗ[ℂ] V} {σ : V → X.R} {o : Ops V}
  {S' : ℕ → Word V → ℂ} {W' : Word V → ℂ} {P' : Word V → Prop} {L' : List (Word V)}

def pricedSparse (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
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
      (ν : ℕ) (R₀ : ℕ × ℕ → Tower E ν)
      (C A : ℝ) (x R : ℕ → ℝ),
    0 ≤ C ∧ 0 ≤ A ∧ growth x R ∧
    Submodule.span ℂ (Set.range a) ⊔ (common F₀).map P₀ = ⊤ ∧ (∀ i, u i - a i ∈ (common F₀).map P₀) ∧
    start stages b R₀ ∧ tested X c β φ ψ t R₀ ∧ short W₀ t ρ D b F₀ ∧
    Module.finrank ℂ (common F₀) = ν ∧
    ∀ δ : ℝ, 0 < δ → ∃ᶠ q in atTop, registered X c β φ ψ π σ S o T W' L (TargetThinQuotient.lower G k U)
      v f u P₀ t (ρ q) ((k : ℝ)/2) A (R q) (slow C (x q)) δ

end
end TargetThinRows

#print axioms TargetThinRows.pricedSparse
