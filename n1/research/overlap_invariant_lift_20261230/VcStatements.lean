import AmCompSpec

/-!
# Bounded operators on the invariant subspace represented by zero extension
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


def Corner (T : Theory) (z : T.H →L[ℂ] T.H) : Prop :=
  (∀ v : T.H, Fixed T (z v)) ∧ (∀ v : T.H, Fixed T (z.adjoint v)) ∧
  ∀ A ∈ localPoly T, ∀ D ∈ localPoly T, (∀ v w : T.U.smooth,
      ⟪(w : T.H),(A v : T.H)⟫_ℂ = ⟪(D w : T.H),(v : T.H)⟫_ℂ) →
    ∀ v w : T.U.smooth, Fixed T v → Fixed T w →
    ⟪(w : T.H),z (A v : T.H)⟫_ℂ = ⟪(D w : T.H),z (v : T.H)⟫_ℂ

def Lifts (T : Theory) (z B : T.H →L[ℂ] T.H) : Prop :=
  Single T B ∧ ∀ v : T.H, Fixed T v → B v = z v

def IsometryClaim : Prop :=
  ∀ {T : Theory}, Seed T → ∀ z : T.H →L[ℂ] T.H, Corner T z →
    ∃! B : T.H →L[ℂ] T.H, Lifts T z B ∧ ‖B‖ = ‖z‖ ∧
      ∃ b : T.U.smooth, (b : T.H) = z T.Ω ∧
        ∀ A ∈ localPoly T, B (A T.Ω : T.H) = (A b : T.H)

def Characterization : Prop :=
  ∀ {T : Theory}, Seed T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ B : T.H →L[ℂ] T.H, Single T B ↔
      ∃ z : T.H →L[ℂ] T.H, Corner T z ∧ (∀ v, z v = B (E v)) ∧
        ∃ b : T.U.smooth, (b : T.H) = z T.Ω ∧
          ∀ A ∈ localPoly T, B (A T.Ω : T.H) = (A b : T.H)

def CornerAlgebra : Prop :=
  ∀ {T : Theory}, Seed T → ∀ z y B C : T.H →L[ℂ] T.H,
    Corner T z → Corner T y → Lifts T z B → Lifts T y C →
      (Corner T z.adjoint ∧ Lifts T z.adjoint B.adjoint) ∧
      (Corner T (z.comp y) ∧ Lifts T (z.comp y) (B.comp C)) ∧
      (Graded T → z.comp y = y.comp z) ∧
      ∀ F : T.H →L[ℂ] T.H, Lifts T z F → B = F

def BoundedCompression : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ A ∈ localPoly T, ∃ z : T.H →L[ℂ] T.H, Corner T z ∧
      ∀ v : T.H, z v = (E (A (E v)) : T.H)

#print axioms VacuumCorner.Corner
#print axioms VacuumCorner.Lifts
#print axioms VacuumCorner.IsometryClaim
#print axioms VacuumCorner.Characterization
#print axioms VacuumCorner.CornerAlgebra
#print axioms VacuumCorner.BoundedCompression
end VacuumCorner
