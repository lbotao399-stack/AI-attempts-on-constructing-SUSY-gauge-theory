import FdClaim

/-!
# Approximation without enlarging the support of a Schwartz test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

def CutClaim : Prop :=
  ∀ f : Test, ∃ u : ℕ → Test, Tendsto u atTop (𝓝 f) ∧
    ∀ n, HasCompactSupport (u n) ∧ tsupport (u n) ⊆ tsupport f

def UniformCut (u : ℕ → Test) : Prop :=
  (∀ n, HasCompactSupport (u n)) ∧
  (∀ (n : ℕ) (x : E4), ‖x‖ < (n : ℝ) + 1 → u n x = 1) ∧
  ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖iteratedFDeriv ℝ i (u n) x‖ ≤ C

#print axioms FieldReconstruction.CutClaim
#print axioms FieldReconstruction.UniformCut
end FieldReconstruction
