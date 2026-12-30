import GoT.Defs

/-!
# The global topology of the determinant-one complex two-by-two matrix group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


def ApproximatePathClaim : Prop :=
  ∀ f : unitInterval → ℂ, Continuous f → ∀ ε : ℝ, 0 < ε →
    ∃ g : unitInterval → ℂ, Continuous g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧
      (∀ t, ‖g t - f t‖ < ε) ∧ ∀ t, t ≠ 0 → t ≠ 1 → g t ≠ 0

def SimpleClaim : Prop := SimplyConnectedSpace SL2

def TopologicalSLClaim : Prop := IsTopologicalGroup SL2 ∧ LocPathConnectedSpace SL2

#print axioms OsReflection.ApproximatePathClaim
#print axioms OsReflection.SimpleClaim
#print axioms OsReflection.TopologicalSLClaim
end OsReflection
