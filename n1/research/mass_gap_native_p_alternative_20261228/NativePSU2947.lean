import XuGap.NativePTransitionCocycle947
namespace XuGap.NativePSU2947
noncomputable section
open scoped Matrix
open Real Complex
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947

/-- The actual special unitary 2x2 matrix group as a subgroup
of invertible complex matrices, retaining the fundamental center. -/
def SU (u:U):Prop := (u:Mat)ᴴ*(u:Mat)=1 ∧ Matrix.det (u:Mat)=1

theorem SU_mul {u v:U} (hu:SU u) (hv:SU v):SU (u*v):=by
  obtain ⟨hu1,hu2⟩:=hu
  obtain ⟨hv1,hv2⟩:=hv
  constructor
  · change ((u:Mat)*(v:Mat))ᴴ*((u:Mat)*(v:Mat))=1
    rw [Matrix.conjTranspose_mul]
    rw [mul_assoc,←mul_assoc ((u:Mat)ᴴ) (u:Mat),hu1,one_mul,hv1]
  · change Matrix.det ((u:Mat)*(v:Mat))=1
    rw [Matrix.det_mul,hu2,hv2,mul_one]

theorem SU_inv {u:U} (hu:SU u):SU u⁻¹:=by
  obtain ⟨hu1,hu2⟩:=hu
  have huv : (u:Mat)*((u⁻¹:U):Mat)=1:=u.val_inv
  have hvu : ((u⁻¹:U):Mat)*(u:Mat)=1:=u.inv_val
  have hU : (u:Mat)ᴴ=((u⁻¹:U):Mat):=by
    calc
      _=((u:Mat)ᴴ*(u:Mat))*((u⁻¹:U):Mat) :=by rw [mul_assoc,huv,mul_one]
      _= _:=by rw [hu1,one_mul]
  constructor
  · change ((u⁻¹:U):Mat)ᴴ*((u⁻¹:U):Mat)=1
    rw [←hU,Matrix.conjTranspose_conjTranspose,hU]
    exact huv
  · have h:=congrArg (fun A:Mat=>Matrix.det A) hvu
    change Matrix.det (((u⁻¹:U):Mat)*(u:Mat))=Matrix.det (1:Mat) at h
    rwa [Matrix.det_mul,hu2,mul_one,Matrix.det_one] at h

def suSubgroup : Subgroup U where
  carrier := {u|SU u}
  mul_mem' := SU_mul
  one_mem' := by simp [SU]
  inv_mem' := SU_inv

theorem gamma1_SU : SU gamma1:=by
  constructor
  · change gamma1Matᴴ*gamma1Mat=1
    have h:gamma1Matᴴ=-gamma1Mat:=by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma1Mat,Matrix.conjTranspose_apply]
    rw [h,neg_mul,gamma1Mat_sq,neg_neg]
  · change Matrix.det gamma1Mat=1
    simp [gamma1Mat,Matrix.det_fin_two,Complex.I_mul_I]

theorem gamma2_SU : SU gamma2:=by
  constructor
  · change gamma2Matᴴ*gamma2Mat=1
    have h:gamma2Matᴴ=-gamma2Mat:=by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma2Mat,Matrix.conjTranspose_apply]
    rw [h,neg_mul,gamma2Mat_sq,neg_neg]
  · change Matrix.det gamma2Mat=1
    simp [gamma2Mat,Matrix.det_fin_two]

theorem gamma_SU (k:Shift):SU (gamma k):=by
  change gamma2^(k 1)*gamma1^(k 0)∈suSubgroup
  exact suSubgroup.mul_mem (suSubgroup.zpow_mem gamma2_SU _) (suSubgroup.zpow_mem gamma1_SU _)

theorem diagonalU_SU (t:ℝ):SU (diagonalU t):=by
  constructor
  · change (diagonalRotation t)ᴴ*diagonalRotation t=1
    have h: (diagonalRotation t)ᴴ=diagonalRotation (-t):=by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonalRotation,Matrix.conjTranspose_apply,Matrix.diagonal,←Complex.exp_conj]
    rw [h,←diagonalRotation_add,neg_add_cancel,diagonalRotation_zero]
  · change Matrix.det (diagonalRotation t)=1
    rw [diagonalRotation,Matrix.det_diagonal,Fin.prod_univ_two]
    simp only [Fin.isValue,if_true,show (1:Fin 2)≠0 by decide,if_false]
    rw [←Complex.exp_add]
    simp

theorem Omega_SU (k:Shift) (x:Vec):SU (Omega k x):=diagonalU_SU _

end
end XuGap.NativePSU2947
#print axioms XuGap.NativePSU2947.SU_mul
#print axioms XuGap.NativePSU2947.SU_inv
#print axioms XuGap.NativePSU2947.gamma1_SU
#print axioms XuGap.NativePSU2947.gamma2_SU
#print axioms XuGap.NativePSU2947.gamma_SU
#print axioms XuGap.NativePSU2947.diagonalU_SU
#print axioms XuGap.NativePSU2947.Omega_SU
