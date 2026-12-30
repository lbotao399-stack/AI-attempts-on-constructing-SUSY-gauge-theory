import GaCommutant
import MixClaim

/-!
# Automorphism laws, charge selection and detection of a second vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

open SectorValue InvariantClosure

def AutomorphismClaim : Prop :=
  ∀ {T : Theory} (G : T.H ≃ₗᵢ[ℂ] T.H),
    Function.Bijective (act T G) ∧ act T G 1 = 1 ∧
    ∀ B C : T.H →L[ℂ] T.H, ∀ c : ℂ,
      act T G (B + C) = act T G B + act T G C ∧
      act T G (c • B) = c • act T G B ∧
      act T G (B * C) = act T G B * act T G C ∧
      act T G B.adjoint = (act T G B).adjoint ∧ ‖act T G B‖ = ‖B‖

def CovarianceClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L},
    Seed T → Total T M → ∀ G, Implements T M γ G →
    ∀ E, Projection T E → ∀ z, Values T E z → ∀ V ∈ M,
      act T G (z V) = z (γ V)

def OddClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L},
    Seed T → Total T M → T.φ ∈ M → γ T.φ = -T.φ →
    ∀ G, Implements T M γ G → ∀ E, Projection T E → ∀ z, Values T E z →
    act T G (z T.φ) = -z T.φ ∧
    (∀ n : ℕ, act T G (z T.φ ^ n) = ((-1 : ℂ) ^ n) • (z T.φ ^ n)) ∧
    (∀ n : ℕ, Odd n → ⟪(T.Ω : T.H),(z T.φ ^ n) T.Ω⟫_ℂ = 0) ∧
    (∀ m n : ℕ, Odd (m+n) →
      ⟪(z T.φ ^ m) T.Ω,(z T.φ ^ n) T.Ω⟫_ℂ = 0)

def SecondClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L},
    Seed T → Graded T → Total T M → T.φ ∈ M → γ T.φ = -T.φ →
    ∀ G, Implements T M γ G → ∀ E, Projection T E → ∀ z, Values T E z →
    (z T.φ ≠ 0 ↔ z T.φ T.Ω ≠ 0) ∧
    (z T.φ ≠ 0 → Fixed T (z T.φ T.Ω) ∧ G (z T.φ T.Ω) = -z T.φ T.Ω ∧
      ⟪(T.Ω : T.H),z T.φ T.Ω⟫_ℂ = 0 ∧
      z T.φ T.Ω ∉ Submodule.span ℂ {(T.Ω : T.H)} ∧
      ¬ SpacetimeMixing.Unique T.U T.Ω)

#print axioms SectorSymmetry.AutomorphismClaim
#print axioms SectorSymmetry.CovarianceClaim
#print axioms SectorSymmetry.OddClaim
#print axioms SectorSymmetry.SecondClaim
end SectorSymmetry
