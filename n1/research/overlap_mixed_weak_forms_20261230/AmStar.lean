import AmPaired

/-!
# The Hilbert adjoint passes the same weak tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {B : T.H →L[ℂ] T.H}

theorem star_test (s : Seed T) (h : Single T B) : Single T (ContinuousLinearMap.adjoint B) := by
  apply one_test s
  intro A p D e v a w b
  obtain ⟨E,q,g⟩ := dual s p
  have d : D ∈ localPoly T := by
    rw [IsAdj.unique (T := T) (X := A) (Y := D) (Z := E) e g]
    exact q
  have m := as_forms s h D d A (IsAdj.symm e) w b v a
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  simpa only [inner_conj_symm] using (congrArg conj m).symm

#print axioms MixedVacuum.star_test
end MixedVacuum
