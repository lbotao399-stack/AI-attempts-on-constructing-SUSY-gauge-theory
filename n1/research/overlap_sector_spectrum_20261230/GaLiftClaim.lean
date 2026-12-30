import GaLaws

/-!
# The sign and moments on the full vacuum algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

def LiftClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L},
    Seed T → Graded T → Stable T M → Total T M → Fourth T M γ →
    T.φ ∈ M → γ T.φ = -T.φ → ∀ G, Implements T M γ G →
    ∀ E, Projection T E → ∀ z, SectorValue.Values T E z →
    ∃! B, Lifts T (z T.φ) B ∧ ‖B‖ = ‖z T.φ‖ ∧
      act T G B = -B ∧
      (∀ n : ℕ, act T G (B ^ n) = ((-1 : ℂ) ^ n) • (B ^ n)) ∧
      (∀ n : ℕ, (B ^ n) T.Ω = (z T.φ ^ n) T.Ω) ∧
      (∀ n : ℕ, Odd n → ⟪(T.Ω : T.H),(B ^ n) T.Ω⟫_ℂ = 0) ∧
      (∀ m n : ℕ, Odd (m+n) → ⟪(B ^ m) T.Ω,(B ^ n) T.Ω⟫_ℂ = 0)

#print axioms SectorSymmetry.LiftClaim
end SectorSymmetry
