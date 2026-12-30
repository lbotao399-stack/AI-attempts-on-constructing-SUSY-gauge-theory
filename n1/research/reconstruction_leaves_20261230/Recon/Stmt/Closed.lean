import LatticeDag.Ring

/-!
# The nodes of the leaf `Ring.AverageClosed`

`φ` is closed under both charges `Q̄_α`. So the matrix elements of `φ_{δ̄_α D}`, where `D` is the coefficient of `φφ`, are errors of the
expansion: `VariationSmall`. The average over the rotations of labels mixes only `δ̄_0 D` and `δ̄_1 D`: `AverageSmall`. The note
averages over pairs of points; here only labels are rotated, so the expansion is used at the points `± t e₁ / 2` only.
[OA Chiral ring relation §6, "Variation"]
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace
open Complex Matrix Filter Topology GoT GoT.Theory LatticeGap LatticeDag.Ring

namespace Recon.Closed

/-- Finitely many matrix elements at the origin control a label of bounded dimension. No label is static here: only the field itself is tested,
without an unknown multiple of the identity. Compare `GoT.Stmt.Separation`. -/
def ZeroTest : Prop := ∀ T : Theory, LabelSpaces T → LabelRotations T → Fields T → Relativity T → FieldInjective T →
  ∀ (n : ℕ) (ℓ : T.L →ₗ[ℂ] ℂ), ∃ (F : Finset (T.U.smooth × T.U.smooth)) (K : ℝ), 0 ≤ K ∧ ∀ V ∈ T.dim n, ∀ (b : ℝ) (e : ℕ → Test),
    ShrinksTo 0 e → (∀ p ∈ F, ∀ᶠ j in atTop, ‖⟪(p.1 : T.H), (T.field V (e j) p.2 : T.H)⟫_ℂ‖ ≤ b) → ‖ℓ V‖ ≤ K * b

/-- Both variations of the coefficient of `φφ` are small. The number `S.c` drops out, because it commutes with the charge. -/
def VariationSmall : Prop := ∀ T : Theory, LabelSpaces T → LabelRotations T → LabelCharges T → Fields T → Relativity T → Charges T →
  Multiplet T → FieldInjective T → ∀ S : T.ShortDistance 6 6, ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ (α : Fin 2) (ℓ : T.L →ₗ[ℂ] ℂ),
    ∃ C, ∀ t, 0 < t → t ≤ r → ‖ℓ (T.δb α (S.D (pair t) (-pair t) T.φ T.φ))‖ ≤ C * t ^ δ

/-- The invariant part inherits the bound. This is about labels only. -/
def AverageSmall : Prop := ∀ T : Theory, LabelSpaces T → LabelRotations T → LabelCharges T → LabelRules T →
  ∀ (n : ℕ) (D A : ℝ → T.L) (δ r : ℝ), (∀ t, 0 < t → D t ∈ T.dim n) → (∀ t g, T.rot g (A t) = A t) →
    (∀ t, 0 < t → D t - A t ∈ T.nonscalar) →
    (∀ (α : Fin 2) (ℓ : T.L →ₗ[ℂ] ℂ), ∃ C, ∀ t, 0 < t → t ≤ r → ‖ℓ (T.δb α (D t))‖ ≤ C * t ^ δ) →
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ t, 0 < t → t ≤ r → ‖ℓ (T.δb 0 (A t))‖ ≤ C * t ^ δ

end Recon.Closed
