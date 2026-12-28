import XuGap.RaisedDual

/-!
# The dual table commutes with linear maps and gives the divergence
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem raisedDual_map (L : V →ₗ[ℂ] W) (D : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    L (raisedDual D i j) = raisedDual (fun r k => L (D r k)) i j := by
  fin_cases i <;> fin_cases j <;> simp [raisedDual]

theorem axialThree_divergence (L : Fin 4 → V →ₗ[ℂ] W) (v : Fin 4 → V) (i j : Fin 4) :
    (∑ k, L k (axialThree v i j k)) =
      raisedDual (fun r k => L r (v k) - L k (v r)) i j := by
  let X : (Fin 4 → V) →ₗ[ℂ] W := ∑ k, (L k).comp (LinearMap.proj k)
  let D := fun r k m : Fin 4 => (if m = r then v k else 0) - (if m = k then v r else 0)
  have hx (u : Fin 4 → V) : X u = ∑ k, L k (u k) := by
    simp [X,LinearMap.sum_apply]
  have e (r k : Fin 4) : X (D r k) = L r (v k) - L k (v r) := by
    simp [hx,D,map_sub,apply_ite (L _),Finset.sum_sub_distrib]
  rw [← hx,axialThree]
  exact (raisedDual_map X D i j).trans (congrArg (fun u => raisedDual u i j)
    (funext fun r => funext fun k => e r k))

#print axioms XuGap.raisedDual_map
#print axioms XuGap.axialThree_divergence

end XuGap
