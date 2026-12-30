import VcStatements

/-!
# A relative commutant in the full space with projection as unit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


def Supported (T : Theory) (z : T.H →L[ℂ] T.H) : Prop :=
  (∀ v : T.H, Fixed T (z v)) ∧ ∀ v : T.H, Fixed T (z.adjoint v)

def Maximal : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ∀ z : T.H →L[ℂ] T.H,
    Corner T z ↔ Supported T z ∧
      ∀ y : T.H →L[ℂ] T.H, Corner T y → z.comp y = y.comp z

def GeneratorTest : Prop :=
  ∀ {T : Theory}, Seed T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ z : T.H →L[ℂ] T.H,
    Corner T z ↔ Supported T z ∧
      ∀ A ∈ localPoly T, ∀ v : T.H,
        z (E (A (E v))) = (E (A (E (z v))) : T.H)

#print axioms VacuumCorner.Supported
#print axioms VacuumCorner.Maximal
#print axioms VacuumCorner.GeneratorTest
end VacuumCorner
