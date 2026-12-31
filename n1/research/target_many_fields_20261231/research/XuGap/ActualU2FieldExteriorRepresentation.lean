import XuGap.ActualU2LinearParticleHole
import Mathlib.Tactic.NoncommRing
namespace XuGap.ActualU2FieldExteriorRepresentation
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2LinearParticleHole
variable {p:ℕ}
def chirSign (b:Bool):ℂ := if b then 1 else -1
def contactB (plus:Fin p→Bool):LinearMap.BilinForm ℂ (PVec p) where
  toFun v:=∑ i, v i • ((chirSign (plus i.1)*pairSign i.2) • LinearMap.proj (partner i))
  map_add' v w:=by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v:=by
    rw [Finset.smul_sum]
    simp [smul_smul,mul_assoc]
theorem contactB_apply (plus:Fin p→Bool) (v w:PVec p) :
    contactB plus v w=∑ i, v i * (chirSign (plus i.1)*pairSign i.2) * w (partner i) := by
  simp [contactB,mul_assoc]
theorem contactB_alt (plus:Fin p→Bool) (v:PVec p) : contactB plus v v=0 := by
  rw [contactB_apply,Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  rw [Fin.sum_univ_two]
  simp [partner,pairSign]
  ring
theorem contactB_zeroQuadratic (plus:Fin p→Bool) :
    (contactB plus).toQuadraticMap=(0:QuadraticForm ℂ (PVec p))-0 := by
  ext v
  rw [LinearMap.BilinMap.toQuadraticMap_apply,contactB_alt,sub_self,QuadraticMap.zero_apply]
def fieldLinear (plus:Fin p→Bool):PVec p→ₗ[ℂ]PEnd p :=
    xLinear plus-(yDual plus).comp (contactB plus)

theorem yDual_square_zero (plus:Fin p→Bool) (d:Module.Dual ℂ (PVec p)) : yDual plus d*yDual plus d=0 := by
  have hh:=yy_linear_anti plus (dualVector d) (dualVector d)
  unfold anti at hh
  have h : (2:ℂ) • (yDual plus d*yDual plus d)=0 := by simpa [yDual,two_smul] using hh
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)
theorem fieldLinear_square (plus:Fin p→Bool) (v:PVec p) :
    fieldLinear plus v*fieldLinear plus v=0 := by
  have hh:=xy_linear_car plus v (contactB plus v)
  rw [contactB_alt,zero_smul] at hh
  change (xLinear plus v-yDual plus (contactB plus v))*(xLinear plus v-yDual plus (contactB plus v))=_
  calc
    _ = xLinear plus v*xLinear plus v + yDual plus (contactB plus v)*yDual plus (contactB plus v) -
        anti (xLinear plus v) (yDual plus (contactB plus v)) := by simp only [sub_mul,mul_sub]; unfold anti; abel
    _ = _ := by rw [xLinear_square,yDual_square_zero,hh,add_zero,sub_zero]
def fieldExterior (plus:Fin p→Bool):PFock p→ₐ[ℂ]PEnd p :=
    ExteriorAlgebra.lift ℂ ⟨fieldLinear plus,fieldLinear_square plus⟩
theorem fieldExterior_generator (plus:Fin p→Bool) (v:PVec p):
    fieldExterior plus (ExteriorAlgebra.ι ℂ v)=xExterior plus (ExteriorAlgebra.ι ℂ v)-yDual plus (contactB plus v) := by
  simp [fieldExterior,fieldLinear,xExterior]
#print axioms contactB_apply
#print axioms contactB_alt
#print axioms contactB_zeroQuadratic
#print axioms yDual_square_zero
#print axioms fieldLinear_square
#print axioms fieldExterior_generator
end
end XuGap.ActualU2FieldExteriorRepresentation
