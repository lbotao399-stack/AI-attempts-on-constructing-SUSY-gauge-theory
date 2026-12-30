import OsFiniteAlgebra
import OsSpinTopology

/-!
# Stone-Weierstrass approximation by finite translation orbits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


def spinEntry (i j : Fin 2) : C(rotations,ℂ) :=
  ⟨fun A => A.val.val i j,matrix_spin.matrix_elem i j⟩

theorem finite_entry (i j : Fin 2) : FiniteShifts (spinEntry i j) := by
  refine ⟨Fin 2,inferInstance,fun l => spinEntry l j,fun k l => k.val.val i l,?_⟩
  intro k g
  change (k.val.val * g.val.val) i j = _
  exact Matrix.mul_apply

theorem finite_separates : finiteAlgebra.SeparatesPoints := by
  intro A B n
  have e : ∃ i j, A.val.val i j ≠ B.val.val i j := by
    by_contra! h
    exact n (Subtype.ext (Subtype.ext (Matrix.ext h)))
  obtain ⟨i,j,m⟩ := e
  exact ⟨_,⟨spinEntry i j,finite_entry i j,rfl⟩,m⟩

theorem approximation : ApproximationClaim := by
  letI := spin_compact
  have a := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    finiteAlgebra finite_separates
  intro f
  exact a.ge (show f ∈ (⊤ : StarSubalgebra ℂ C(rotations,ℂ)) from trivial)

#print axioms OsReflection.spinEntry
#print axioms OsReflection.finite_entry
#print axioms OsReflection.finite_separates
#print axioms OsReflection.approximation
end OsReflection
