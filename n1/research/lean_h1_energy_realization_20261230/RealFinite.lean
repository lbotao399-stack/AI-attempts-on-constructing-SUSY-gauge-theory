import EnergyClaim

/-!
# An equivalent finite measure on the same Borel space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

theorem equivalent_finite (ρ : Measure ℝ) [SFinite ρ] :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ρ ≪ ν ∧ ν ≪ ρ :=
  exists_isFiniteMeasure_absolutelyContinuous ρ

#print axioms GoT.Realization.equivalent_finite
end GoT.Realization
