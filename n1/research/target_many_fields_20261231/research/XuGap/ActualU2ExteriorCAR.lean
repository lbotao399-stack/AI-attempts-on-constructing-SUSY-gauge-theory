import XuGap.ActualU2ExteriorBerezin
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
namespace XuGap.ActualU2ExteriorCAR
noncomputable section
open scoped Matrix BigOperators
open CliffordAlgebra
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
local notation "Q0" => (0:QuadraticForm ℂ V)
local notation "E" => CliffordAlgebra Q0
def creation (v:V) : E→ₗ[ℂ]E:=LinearMap.mulLeft ℂ (ι Q0 v)
def annihilation (d:Module.Dual ℂ V) : E→ₗ[ℂ]E:=contractLeft (Q:=Q0) d
theorem creation_apply (v:V) (x:E) : creation v x=ι Q0 v*x := rfl
theorem annihilation_apply (d:Module.Dual ℂ V) (x:E) : annihilation d x=contractLeft (Q:=Q0) d x := rfl
theorem creation_anti (v w:V) :
    (creation v).comp (creation w)+(creation w).comp (creation v)=0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.zero_apply,creation_apply,←mul_assoc,←add_mul]
  rw [ι_mul_ι_add_swap_of_isOrtho (.all _ _),zero_mul]
theorem annihilation_anti (d e:Module.Dual ℂ V) :
    (annihilation d).comp (annihilation e)+(annihilation e).comp (annihilation d)=0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.zero_apply,annihilation_apply]
  rw [contractLeft_comm d e x,neg_add_cancel]
theorem mixed_car (d:Module.Dual ℂ V) (v:V) :
    (annihilation d).comp (creation v)+(creation v).comp (annihilation d)= (d v) • LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply,LinearMap.comp_apply,creation_apply,annihilation_apply,LinearMap.smul_apply,LinearMap.id_apply]
  rw [contractLeft_ι_mul]
  abel
theorem creation_annihilation_sum_square (d:Module.Dual ℂ V) (v:V) :
    ((creation v+annihilation d).comp (creation v+annihilation d))=(d v) • LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply,LinearMap.comp_apply,creation_apply,annihilation_apply,LinearMap.smul_apply,LinearMap.id_apply,mul_add,_root_.map_add,contractLeft_ι_mul,←mul_assoc]
  simp only [ι_sq_scalar,QuadraticMap.zero_apply,map_zero,zero_mul,contractLeft_contractLeft]
  abel
#print axioms creation_apply
#print axioms annihilation_apply
#print axioms creation_anti
#print axioms annihilation_anti
#print axioms mixed_car
#print axioms creation_annihilation_sum_square
end
end XuGap.ActualU2ExteriorCAR
