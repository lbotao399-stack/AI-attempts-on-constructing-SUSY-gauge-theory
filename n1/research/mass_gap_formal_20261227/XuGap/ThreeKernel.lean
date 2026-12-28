import XuGap.DualDerivative

/-!
# The dual of a vector annihilated by a linear map is annihilated too
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem axialThree_kernel (L : V →ₗ[ℂ] W) (v : Fin 4 → V)
    (h : ∀ i, L (v i) = 0) (i j k : Fin 4) :
    L (axialThree v i j k) = 0 := by
  let D := fun r s m : Fin 4 => (if m = r then v s else 0) - (if m = s then v r else 0)
  let X := L.comp (LinearMap.proj k : (Fin 4 → V) →ₗ[ℂ] V)
  have hx (r s) : X (D r s) = 0 := by
    simp [X,D,apply_ite L,h]
  change X (raisedDual D i j) = 0
  rw [raisedDual_map]
  simp only [hx]
  fin_cases i <;> fin_cases j <;> simp [raisedDual]

#print axioms XuGap.axialThree_kernel

end XuGap
