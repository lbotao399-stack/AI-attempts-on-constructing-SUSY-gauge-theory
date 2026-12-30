import SlbClaim

/-! The number of occupied slab cells is at most 2n+2 for spacing ≤ 1/2.
Endpoint contributions may depend on the external word. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open OsReflection
namespace SlabFields

def ChessClaim : Prop :=
  ∀ {W : Type} {K : W → W → ℂ} (S : Space W), Realizes K S →
    letI := S.normed
    letI := S.inner
    letI := S.complete
    ∀ (A D : W → W) (C ρ : ℝ), 1 ≤ C → 0 ≤ ρ → (∀ i j, K (A i) j = K i (D j)) →
    (∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ j : ℕ in atTop, ∃ m : ℕ, m ≤ 2*(2^j)+2 ∧
      ‖K i ((D ∘ A)^[2^j] i)‖ ≤ L * C^m * ρ^(2*2^j : ℕ)) →
    ∃! F : S.H →L[ℂ] S.H, ‖F‖ ≤ C * ρ ∧ (∀ i, F (vector S i) = vector S (A i)) ∧
      (∀ i, F.adjoint (vector S i) = vector S (D i)) ∧
      ∀ i j, ⟪vector S i,F (vector S j)⟫_ℂ = K i (A j)

#print axioms SlabFields.ChessClaim
end SlabFields
