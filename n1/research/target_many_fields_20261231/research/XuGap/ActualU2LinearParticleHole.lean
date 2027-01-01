import XuGap.ActualU2PairParticleHole
namespace XuGap.ActualU2LinearParticleHole
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole
variable {p:ℕ}
def linearOps (op:PairSlot p→PEnd p):PVec p→ₗ[ℂ]PEnd p where
  toFun v:=∑ i,v i • op i
  map_add' v w:=by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v:=by
    rw [Finset.smul_sum]
    simp [smul_smul]
theorem linearOps_basis (op:PairSlot p→PEnd p) (i:PairSlot p) : linearOps op (basisVec i)=op i := by
  simp [linearOps,basisVec,Pi.single_apply,ite_smul]
theorem anti_linearOps (op q:PairSlot p→PEnd p) (v w:PVec p) :
    anti (linearOps op v) (linearOps q w)=∑ i,∑ j,(v i*w j)•anti (op i) (q j) := by
  unfold anti linearOps
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,
    ←Finset.sum_add_distrib,smul_add]
  simp only [Finset.smul_sum,smul_smul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun j i=>(w j*v i)•(op i*q j))]
  simp only [mul_comm]

def xLinear (plus:Fin p→Bool) : PVec p→ₗ[ℂ]PEnd p:=linearOps (xOp plus)
def yLinear (plus:Fin p→Bool) : PVec p→ₗ[ℂ]PEnd p:=linearOps (yOp plus)
def dualVector : Module.Dual ℂ (PVec p)→ₗ[ℂ]PVec p where
  toFun d i:=d (basisVec i)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def yDual (plus:Fin p→Bool) := (yLinear plus).comp (dualVector (p:=p))
theorem xx_linear_anti (plus:Fin p→Bool) (v w:PVec p) : anti (xLinear plus v) (xLinear plus w)=0 := by
  rw [xLinear,anti_linearOps]
  simp [xx_anti]
theorem yy_linear_anti (plus:Fin p→Bool) (v w:PVec p) : anti (yLinear plus v) (yLinear plus w)=0 := by
  rw [yLinear,anti_linearOps]
  simp [yy_anti]
theorem vec_basis_expand (v:PVec p) : (∑ i,v i • basisVec i)=v := by
  funext j
  simp [basisVec,Pi.single_apply,mul_ite]
theorem xy_linear_car (plus:Fin p→Bool) (v:PVec p) (d:Module.Dual ℂ (PVec p)) :
    anti (xLinear plus v) (yDual plus d)=d v • (1:PEnd p) := by
  change anti (linearOps (xOp plus) v) (linearOps (yOp plus) (fun i=>d (basisVec i)))=_
  rw [anti_linearOps]
  simp only [xy_anti,smul_smul,mul_ite,mul_one,mul_zero,zero_smul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,←Finset.sum_smul]
  have hh:=congrArg d (vec_basis_expand v)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  rw [hh]
theorem xLinear_square (plus:Fin p→Bool) (v:PVec p) : xLinear plus v*xLinear plus v=0 := by
  have hh:=xx_linear_anti plus v v
  unfold anti at hh
  have h : (2:ℂ) • (xLinear plus v*xLinear plus v)=0 := by simpa [two_smul] using hh
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)
def xExterior (plus:Fin p→Bool) : PFock p→ₐ[ℂ]PEnd p :=
  ExteriorAlgebra.lift ℂ ⟨xLinear plus,xLinear_square plus⟩
theorem xExterior_generator (plus:Fin p→Bool) (v:PVec p) :
    xExterior plus (ExteriorAlgebra.ι ℂ v)=xLinear plus v := by simp [xExterior]
#print axioms linearOps_basis
#print axioms anti_linearOps
#print axioms xx_linear_anti
#print axioms yy_linear_anti
#print axioms vec_basis_expand
#print axioms xy_linear_car
#print axioms xLinear_square
#print axioms xExterior_generator
end
end XuGap.ActualU2LinearParticleHole
