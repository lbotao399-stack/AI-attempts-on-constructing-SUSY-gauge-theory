import WtStmt

/-!
# Weak closedness of the algebra on the ambient Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


def Approximated (T : Theory) (B : T.H →L[ℂ] T.H) : Prop :=
  ∀ n : ℕ, ∀ v w : Fin n → T.H, ∀ ε : ℝ, 0 < ε →
    ∃ C, Single T C ∧ ∀ i, ‖⟪w i,B (v i)⟫_ℂ - ⟪w i,C (v i)⟫_ℂ‖ < ε

def FullClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    Single T 1 ∧
    (∀ B : T.H →L[ℂ] T.H, Single T B ↔ Approximated T B) ∧
    (∀ B : T.H →L[ℂ] T.H, Single T B → Single T B.adjoint) ∧
    (∀ B : T.H →L[ℂ] T.H, Single T B → ∀ c : ℂ, Single T (c • B)) ∧
    ∀ B C : T.H →L[ℂ] T.H, Single T B → Single T C →
      Single T (B+C) ∧ Single T (B.comp C) ∧ B.comp C = C.comp B

#print axioms InvariantClosure.Approximated
#print axioms InvariantClosure.FullClaim
end InvariantClosure
