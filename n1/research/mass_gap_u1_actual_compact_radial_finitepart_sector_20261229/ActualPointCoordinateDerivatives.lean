import XuGap.ActualPointWardCatalogue
import XuGap.WeylActions
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H V τ:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [AddCommGroup V] [Module ℂ V] {D:Submodule ℂ H} {G:Superalgebra D}
 (P:PointMultiplet G V τ)
def actualPointCoordinateDerivative (j:Fin 4):Module.End ℂ V:=
  if j=0 then (1/2:ℂ) • (P.deriv 0 0+P.deriv 1 1)
  else if j=1 then (1/2:ℂ) • (P.deriv 0 1+P.deriv 1 0)
  else if j=2 then (Complex.I/2) • (P.deriv 0 1-P.deriv 1 0)
  else (1/2:ℂ) • (P.deriv 0 0-P.deriv 1 1)
set_option maxHeartbeats 1500000 in
theorem actualPointCoordinateDerivative_action (j:Fin 4) (f:τ) (p:Bool) (v:V):
    P.smear f p (actualPointCoordinateDerivative P j v)=translationAction (G.P j) (P.smear f p v):=by
  fin_cases j <;> simp [actualPointCoordinateDerivative,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,map_add,map_sub,map_smul,P.hd,Superalgebra.deriv,bispinor,
    translationAction,gradedAction_even,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_sub,smul_smul,Complex.I_mul_I] <;> module
#print axioms XuGap.actualPointCoordinateDerivative_action
end XuGap
