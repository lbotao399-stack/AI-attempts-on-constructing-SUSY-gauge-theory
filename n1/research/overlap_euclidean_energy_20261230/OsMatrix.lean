import OsCorrectionClaim
import OsHermitian

/-!
# Equivalence to Mathlib positive semidefiniteness on every finite family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open scoped ComplexOrder

theorem expanded {ι : Type} [Fintype ι] (A : ι → ι → ℂ) (c : ι → ℂ) :
    dotProduct (star c) ((Matrix.of A).mulVec c) = quadratic A c := by
  unfold Matrix.mulVec dotProduct quadratic
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change conj (c i) * (A i j * c j) = conj (c i) * (c j * A i j)
  rw [mul_comm (A i j)]

theorem matrices : MatrixClaim := by
  intro W K
  constructor
  · intro p ι f u
    refine ⟨Matrix.IsHermitian.ext (fun i j => OsReflection.reverse p (u j) (u i)),?_⟩
    intro c
    rw [expanded,Complex.nonneg_iff]
    exact ⟨(p u c).2,(p u c).1.symm⟩
  · intro p ι f u c
    have d := (p u).2 c
    rw [expanded,Complex.nonneg_iff] at d
    exact ⟨d.2.symm,d.1⟩

#print axioms OsReflection.expanded
#print axioms OsReflection.matrices
end OsReflection
