import XuGap.ActualU2ExteriorCAR
import Mathlib.Tactic.NoncommRing
namespace XuGap.ActualU2ExteriorDerivation
noncomputable section
open CliffordAlgebra
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => ExteriorAlgebra ℂ V
theorem contract_product (d:Module.Dual ℂ V) (x y:E) :
    contractLeft d (x*y)=contractLeft d x*y+involute x*contractLeft d y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [contractLeft_algebraMap_mul,contractLeft_algebraMap,zero_mul,zero_add,involute.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
  | add x z hx hz =>
    simp only [add_mul,map_add,hx,hz]
    abel
  | ι_mul x u hx =>
    rw [mul_assoc,contractLeft_ι_mul,hx,contractLeft_ι_mul,map_mul,involute_ι]
    simp only [mul_add,sub_mul,smul_mul_assoc,neg_mul]
    rw [mul_assoc,sub_add_eq_add_sub]
    simp only [mul_assoc]
    abel
theorem graded_commute_generator (x:E) (v:V) :
    involute x*ExteriorAlgebra.ι ℂ v=ExteriorAlgebra.ι ℂ v*x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [involute.commutes]
    exact Algebra.commutes _ _
  | add x y hx hy =>
    simp [map_add,add_mul,mul_add,hx,hy]
  | ι_mul x u hx =>
    rw [map_mul,involute_ι,mul_assoc,hx,←mul_assoc]
    have h : -(ExteriorAlgebra.ι ℂ u)*ExteriorAlgebra.ι ℂ v=ExteriorAlgebra.ι ℂ v*ExteriorAlgebra.ι ℂ u := by
      rw [neg_mul]
      exact neg_eq_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    change (-(ExteriorAlgebra.ι ℂ u)*ExteriorAlgebra.ι ℂ v)*x=_
    rw [h,mul_assoc]
theorem even_pair_commute_generator (u v w:V):
    (ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v)*ExteriorAlgebra.ι ℂ w =
    ExteriorAlgebra.ι ℂ w*(ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v) := by
  have h:=graded_commute_generator (ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v) w
  simpa [map_mul,involute_ι,neg_mul_neg] using h
#print axioms contract_product
#print axioms graded_commute_generator
#print axioms even_pair_commute_generator
end
end XuGap.ActualU2ExteriorDerivation
