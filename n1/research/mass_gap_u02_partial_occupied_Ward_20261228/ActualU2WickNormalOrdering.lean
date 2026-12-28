import XuGap.ActualU2ExteriorCAR
namespace XuGap.ActualU2WickNormalOrdering
noncomputable section
open CliffordAlgebra
variable {V W:Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
local notation "Q0" => (0:QuadraticForm ℂ V)
local notation "E" => CliffordAlgebra Q0
local notation "EndW" => Module.End ℂ W
variable (X:CliffordAlgebra (0:QuadraticForm ℂ V)→ₐ[ℂ]Module.End ℂ W)
variable (Y:Module.Dual ℂ V→ₗ[ℂ]Module.End ℂ W)
variable (bra:W→ₗ[ℂ]ℂ)
variable (hcar:∀ (u:V) (d:Module.Dual ℂ V) (z:W), X (ι (0:QuadraticForm ℂ V) u) (Y d z)+Y d (X (ι (0:QuadraticForm ℂ V) u) z)=d u • z)
variable (hv:∀ (d:Module.Dual ℂ V) (z:W),bra (Y d z)=0)
include hcar hv in
/-- Moving one adjoint to the bra produces the oriented contraction,
    for an arbitrary ket and every exterior degree. -/
theorem reverse_move_annihilation (d:Module.Dual ℂ V) (x:E) (z:W) :
    bra (X (reverse x) (Y d z))=bra (X (reverse (contractLeft d x)) z) := by
  induction x using CliffordAlgebra.left_induction generalizing z with
  | algebraMap c =>
    rw [reverse.commutes, X.commutes, contractLeft_algebraMap, map_zero, map_zero, LinearMap.zero_apply, map_zero]
    simp [Algebra.algebraMap_eq_smul_one,hv]
  | add a b ha hb =>
    simp only [map_add,LinearMap.add_apply,ha,hb]
  | ι_mul x u hx =>
    rw [reverse.map_mul,reverse_ι,map_mul,Module.End.mul_apply]
    rw [show X (ι Q0 u) (Y d z)=d u • z-Y d (X (ι Q0 u) z) by
      exact eq_sub_of_add_eq (hcar u d z)]
    rw [map_sub,map_sub,map_smul,map_smul,hx,contractLeft_ι_mul, map_sub,map_smul]
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,reverse.map_mul,reverse_ι,map_mul,Module.End.mul_apply]

variable (B:LinearMap.BilinForm ℂ V)
variable (hB:B.toQuadraticMap=(0:QuadraticForm ℂ V)-0)
variable (F:CliffordAlgebra (0:QuadraticForm ℂ V)→ₐ[ℂ]Module.End ℂ W)
variable (hF:∀ (u:V) (z:W),F (ι (0:QuadraticForm ℂ V) u) z=X (ι (0:QuadraticForm ℂ V) u) z-Y (B u) z)
include hcar hv hF in
/-- Exact Wick normal ordering on the full exterior algebra, before
    any integration or division. The reversal preserves physical word order. -/
theorem exterior_wick_normal_order (x:E) (z:W) :
    bra (F (reverse x) z)=bra (X (reverse (changeForm hB x)) z) := by
  induction x using CliffordAlgebra.left_induction generalizing z with
  | algebraMap c =>
    rw [changeForm_algebraMap,reverse.commutes,F.commutes,X.commutes]
  | add a b ha hb =>
    simp only [map_add,LinearMap.add_apply,ha,hb]
  | ι_mul x u hx =>
    rw [reverse.map_mul,reverse_ι,map_mul,Module.End.mul_apply,hx,hF]
    simp only [map_sub,changeForm_ι_mul,reverse.map_mul,reverse_ι,map_mul,Module.End.mul_apply,LinearMap.sub_apply]
    rw [reverse_move_annihilation X Y bra hcar hv]
#print axioms reverse_move_annihilation
#print axioms exterior_wick_normal_order
end
end XuGap.ActualU2WickNormalOrdering
