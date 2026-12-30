import OsSpaceClaim

/-! The slab moment argument on the original reflected word space,
before positing any Hilbert-space field operator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open OsReflection
namespace SlabFields
variable {W : Type}

def Reflected (K : W → W → ℂ) (A D : Module.End ℂ (W →₀ ℂ)) : Prop :=
  ∀ a b, form K (A (atom a)) (atom b) = form K (atom a) (D (atom b))

/-- Only diagonal entries on individual words are required. The constant
and the scale at which the estimate starts may depend on the word. -/
def Growth (K : W → W → ℂ) (A D : Module.End ℂ (W →₀ ℂ)) (γ : ℝ) : Prop :=
  ∀ a, ∃ C : ℝ, ∀ᶠ j : ℕ in atTop,
    ‖form K (atom a) (((D * A) ^ (2^j)) (atom a))‖ ≤ C * (γ^2)^(2^j : ℕ)

def SlabClaim : Prop :=
  ∀ {W : Type} {K : W → W → ℂ} (S : Space W), Realizes K S →
    letI := S.normed
    letI := S.inner
    letI := S.complete
    ∀ (A D : Module.End ℂ (W →₀ ℂ)) (γ : ℝ), 0 ≤ γ → Reflected K A D → Growth K A D γ →
    ∃! F : S.H →L[ℂ] S.H, ‖F‖ ≤ γ ∧ (∀ u, F (S.read u) = S.read (A u)) ∧
      (∀ u, F.adjoint (S.read u) = S.read (D u)) ∧
      ∀ u v, ⟪S.read u,F (S.read v)⟫_ℂ = form K u (A v)

def WordClaim : Prop :=
  ∀ {W : Type} {K : W → W → ℂ} (S : Space W), Realizes K S →
    letI := S.normed
    letI := S.inner
    letI := S.complete
    ∀ (A D : W → W) (γ : ℝ), 0 ≤ γ → (∀ i j, K (A i) j = K i (D j)) →
    (∀ i, ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ‖K i ((D ∘ A)^[2^j] i)‖ ≤ C * (γ^2)^(2^j : ℕ)) →
    ∃! F : S.H →L[ℂ] S.H, ‖F‖ ≤ γ ∧ (∀ i, F (vector S i) = vector S (A i)) ∧
      (∀ i, F.adjoint (vector S i) = vector S (D i)) ∧
      ∀ i j, ⟪vector S i,F (vector S j)⟫_ℂ = K i (A j)

#print axioms SlabFields.Reflected
#print axioms SlabFields.Growth
#print axioms SlabFields.SlabClaim
#print axioms SlabFields.WordClaim
end SlabFields
