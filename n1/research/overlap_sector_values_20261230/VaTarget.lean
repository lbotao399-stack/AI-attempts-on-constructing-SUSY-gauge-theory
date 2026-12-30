import VaRules

/-!
# Field values before selecting a sector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

def Target : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → EnergyBound T → Derivatives T →
    Variations T → Rotations T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∃! z, Values T E z ∧
      (∀ V, Corner T (z V) ∧ z (T.star V) = (z V).adjoint ∧
        (T.par V = -V → z V = 0) ∧ (∃! Z, Lifts T (z V) Z ∧ ‖Z‖ = ‖z V‖)) ∧
      (∀ μ V, z (T.der μ V) = 0) ∧
      (∀ a V, z (T.δ a V) = 0 ∧ z (T.δb a V) = 0) ∧
      (∀ g V, z (T.rot g V) = z V) ∧ (∀ V ∈ T.nonscalar, z V = 0) ∧
      (∀ n : ℕ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
        (b : F ≃ₗ[ℂ] T.dim n), ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖z (b v)‖ ≤ C * ‖v‖) ∧
      (∀ V, ∃ C s, 0 ≤ C ∧ ∀ h : Test,
        ‖(∫ x, h x)‖ * ‖z V‖ ≤ C * (s : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ E4 ℂ) h)

#print axioms SectorValue.Target
end SectorValue
