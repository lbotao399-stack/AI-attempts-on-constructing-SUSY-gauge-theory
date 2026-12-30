import OsFiniteClaim

/-!
# Kernels with finitely many independent shifts form a star subalgebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {f g : C(rotations,ℂ)}

theorem finite_constant (z : ℂ) : FiniteShifts (ContinuousMap.const rotations z) := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ _ => z,?_⟩
  intro k g
  simp

theorem finite_add (a : FiniteShifts f) (b : FiniteShifts g) : FiniteShifts (f+g) := by
  obtain ⟨I,i,F,x,p⟩ := a
  obtain ⟨J,j,G,y,q⟩ := b
  refine ⟨I ⊕ J,inferInstance,Sum.elim F G,fun k => Sum.elim (x k) (y k),?_⟩
  intro k h
  rw [ContinuousMap.add_apply,p,q,Fintype.sum_sum_type]
  rfl

theorem finite_mul (a : FiniteShifts f) (b : FiniteShifts g) : FiniteShifts (f*g) := by
  obtain ⟨I,i,F,x,p⟩ := a
  obtain ⟨J,j,G,y,q⟩ := b
  refine ⟨I × J,inferInstance,fun z => F z.1 * G z.2,fun k z => x k z.1 * y k z.2,?_⟩
  intro k h
  rw [ContinuousMap.mul_apply,p,q,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [ContinuousMap.mul_apply,mul_mul_mul_comm]

theorem finite_star (a : FiniteShifts f) : FiniteShifts (star f) := by
  obtain ⟨I,i,F,x,p⟩ := a
  refine ⟨I,i,fun z => star (F z),fun k z => star (x k z),?_⟩
  intro k h
  simp only [ContinuousMap.star_apply,p,Complex.star_def,map_sum,map_mul]

def finiteAlgebra : StarSubalgebra ℂ C(rotations,ℂ) where
  carrier := {f | FiniteShifts f}
  add_mem' := finite_add
  mul_mem' := finite_mul
  algebraMap_mem' := finite_constant
  star_mem' := finite_star

#print axioms OsReflection.finite_constant
#print axioms OsReflection.finite_add
#print axioms OsReflection.finite_mul
#print axioms OsReflection.finite_star
#print axioms OsReflection.finiteAlgebra
end OsReflection
