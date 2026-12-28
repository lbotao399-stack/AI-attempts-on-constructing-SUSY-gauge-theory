import XuGap.ActualU2ExteriorCAR
import Mathlib.Tactic.Module
namespace XuGap.ActualU2SinglePairWick
noncomputable section
open CliffordAlgebra ActualU2ExteriorCAR
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => ExteriorAlgebra ℂ V
def wedgeB (b:ℂ) (d e:Module.Dual ℂ V):LinearMap.BilinForm ℂ V where
  toFun u:= b • (d u • e-e u • d)
  map_add' u v:=by simp [map_add,add_smul,smul_sub]; abel
  map_smul' c u:=by simp [smul_smul,smul_sub, mul_assoc,mul_left_comm,mul_comm]
theorem wedgeB_zero (b:ℂ) (d e:Module.Dual ℂ V):
    (wedgeB b d e).toQuadraticMap=(0:QuadraticForm ℂ V)-0 := by
  ext u
  rw [LinearMap.BilinMap.toQuadraticMap_apply,sub_self,QuadraticMap.zero_apply]
  change b*(d u*e u-e u*d u)=0
  rw [mul_comm (e u) (d u),sub_self,mul_zero]
theorem paired_contract_create (d e:Module.Dual ℂ V) (u:V) (x:E):
    contractLeft e (contractLeft d (ExteriorAlgebra.ι ℂ u*x))=
      d u • contractLeft e x-e u • contractLeft d x+
        ExteriorAlgebra.ι ℂ u*contractLeft e (contractLeft d x) := by
  rw [contractLeft_ι_mul,map_sub,map_smul,contractLeft_ι_mul]
  simp only [ExteriorAlgebra.ι]
  abel
theorem wedgeB_contract (b:ℂ) (d e:Module.Dual ℂ V) (u:V) (x:E):
    contractLeft (wedgeB b d e u) x=b • (d u • contractLeft e x-e u • contractLeft d x) := by
  change contractLeft (b • (d u • e-e u • d)) x=_
  rw [map_smul,map_sub,map_smul,map_smul]
  rfl
theorem wedgeB_contract_pair_zero (b:ℂ) (d e:Module.Dual ℂ V) (u:V) (x:E):
    contractLeft (wedgeB b d e u) (contractLeft e (contractLeft d x))=0 := by
  rw [wedgeB_contract,contractLeft_contractLeft]
  rw [contractLeft_comm (d:=d) (d':=e),contractLeft_contractLeft,map_zero,neg_zero]
  simp
theorem single_pair_changeForm (b:ℂ) (d e:Module.Dual ℂ V) (x:E):
    changeForm (wedgeB_zero b d e) x=x-b • contractLeft e (contractLeft d x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [changeForm_algebraMap,contractLeft_algebraMap,map_zero,smul_zero,sub_zero]
  | add x y hx hy =>
    rw [map_add,hx,hy,map_add,map_add,smul_add]
    abel
  | ι_mul x u hx =>
    rw [changeForm_ι_mul,hx,mul_sub,mul_smul_comm,map_sub,map_smul,wedgeB_contract_pair_zero,smul_zero,sub_zero,wedgeB_contract,paired_contract_create,smul_add,smul_sub]
    simp only [ExteriorAlgebra.ι]
    abel
#print axioms wedgeB_zero
#print axioms paired_contract_create
#print axioms wedgeB_contract
#print axioms wedgeB_contract_pair_zero
#print axioms single_pair_changeForm
end
end XuGap.ActualU2SinglePairWick
