import Mathlib
namespace XuGap.NativePTransitions947
noncomputable section
open scoped Matrix
open Real Complex

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev U := Matˣ
abbrev Vec := Fin 4→ℝ
abbrev Shift := Fin 4→ℤ

def gamma1Mat : Mat := !![0,Complex.I;Complex.I,0]
def gamma2Mat : Mat := !![0,1;-1,0]

theorem gamma1Mat_sq : gamma1Mat*gamma1Mat=-(1:Mat):=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma1Mat,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I,Matrix.one_apply]
theorem gamma2Mat_sq : gamma2Mat*gamma2Mat=-(1:Mat):=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma2Mat,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
theorem gammaMat_anti : gamma1Mat*gamma2Mat=-(gamma2Mat*gamma1Mat):=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma1Mat,gamma2Mat,Matrix.mul_apply,Fin.sum_univ_two]

def gamma1 : U := ⟨gamma1Mat,-gamma1Mat,by rw [mul_neg,gamma1Mat_sq,neg_neg],by rw [neg_mul,gamma1Mat_sq,neg_neg]⟩
def gamma2 : U := ⟨gamma2Mat,-gamma2Mat,by rw [mul_neg,gamma2Mat_sq,neg_neg],by rw [neg_mul,gamma2Mat_sq,neg_neg]⟩

def centralMinus : U := ⟨-1,-1,by simp,by simp⟩

theorem centralMinus_central (g:U) : centralMinus*g=g*centralMinus:=by
  apply Units.ext
  simp [centralMinus]
theorem centralMinus_sq : centralMinus^2=1:=by
  apply Units.ext
  simp [centralMinus,pow_two]
theorem gamma1_sq : gamma1^2=centralMinus:=by
  apply Units.ext
  simp [gamma1,centralMinus,pow_two,gamma1Mat_sq]
theorem gamma2_sq : gamma2^2=centralMinus:=by
  apply Units.ext
  simp [gamma2,centralMinus,pow_two,gamma2Mat_sq]
theorem gamma_anti : gamma1*gamma2=centralMinus*(gamma2*gamma1):=by
  apply Units.ext
  simp [gamma1,gamma2,centralMinus,gammaMat_anti]

def diagonalRotation (t:ℝ):Mat:=Matrix.diagonal (fun i:Fin 2=>if i=0 then Complex.exp (Complex.I*(t:ℂ)) else Complex.exp (-Complex.I*(t:ℂ)))

theorem diagonalRotation_zero : diagonalRotation 0=1:=by
  unfold diagonalRotation
  simp
theorem diagonalRotation_add (x y:ℝ):diagonalRotation (x+y)=diagonalRotation x*diagonalRotation y:=by
  rw [diagonalRotation,diagonalRotation,diagonalRotation,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h:i=0
  · simp [h,Complex.ofReal_add,mul_add,Complex.exp_add]
  · simp [h,Complex.ofReal_add,mul_add,Complex.exp_add]

def diagonalU (t:ℝ):U:=⟨diagonalRotation t,diagonalRotation (-t),by rw [←diagonalRotation_add,add_neg_cancel,diagonalRotation_zero],
  by rw [←diagonalRotation_add,neg_add_cancel,diagonalRotation_zero]⟩

theorem diagonalU_add (x y:ℝ):diagonalU (x+y)=diagonalU x*diagonalU y:=Units.ext (diagonalRotation_add x y)
theorem diagonalU_zero : diagonalU 0=1:=Units.ext diagonalRotation_zero

theorem diagonalU_pi : diagonalU Real.pi=centralMinus:=by
  apply Units.ext
  unfold diagonalU centralMinus diagonalRotation
  ext i j
  have hp : Complex.exp (Complex.I*(Real.pi:ℂ))=-1:=by rw [mul_comm,Complex.exp_pi_mul_I]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,hp,Complex.exp_neg,Matrix.one_apply]

def gamma (k:Shift):U:=gamma2^(k 1)*gamma1^(k 0)

def shiftVec (k:Shift) (x:Vec):Vec:=fun i=>x i+(k i:ℝ)

def theta (k:Shift) (x:Vec):ℝ:=
  Real.pi*((k 0:ℝ)*x 1+2*(k 2:ℝ)*x 3)

def Omega (k:Shift) (x:Vec):U:=diagonalU (theta k x)

theorem theta_cocycle (k l:Shift) (x:Vec):
    theta k (shiftVec l x)+theta l x=
      theta (k+l) x + Real.pi*((k 0*l 1:ℤ):ℝ) + (2*Real.pi)*((k 2*l 3:ℤ):ℝ):=by
  simp [theta,shiftVec]
  ring

theorem diagonalU_int (t:ℝ) (z:ℤ):diagonalU ((z:ℝ)*t)=(diagonalU t)^z:=by
  let f : Multiplicative ℝ →* U :=
    { toFun := fun x=>diagonalU (Multiplicative.toAdd x)
      map_one' := diagonalU_zero
      map_mul' := fun x y=>diagonalU_add _ _ }
  have h:=map_zpow f (Multiplicative.ofAdd t) z
  change diagonalU ((z:ℤ)•t)=(diagonalU t)^z at h
  simpa only [zsmul_eq_mul] using h

theorem diagonalU_twoPi_int (z:ℤ):diagonalU (2*Real.pi*(z:ℝ))=1:=by
  rw [mul_comm,diagonalU_int]
  have h:diagonalU (2*Real.pi)=1:=by rw [two_mul,diagonalU_add,diagonalU_pi,←pow_two,centralMinus_sq]
  simp [h]

theorem Omega_cocycle (k l:Shift) (x:Vec):
    Omega k (shiftVec l x)*Omega l x = centralMinus^(k 0*l 1)*Omega (k+l) x:=by
  unfold Omega
  rw [←diagonalU_add,theta_cocycle,diagonalU_add,diagonalU_add,diagonalU_twoPi_int,mul_one,mul_comm Real.pi,diagonalU_int,diagonalU_pi]
  have hc : Commute centralMinus (diagonalU (theta (k+l) x)):=centralMinus_central _
  exact (hc.zpow_left _).eq.symm

end
end XuGap.NativePTransitions947
#print axioms XuGap.NativePTransitions947.gamma1Mat_sq
#print axioms XuGap.NativePTransitions947.gamma2Mat_sq
#print axioms XuGap.NativePTransitions947.gammaMat_anti
#print axioms XuGap.NativePTransitions947.centralMinus_central
#print axioms XuGap.NativePTransitions947.centralMinus_sq
#print axioms XuGap.NativePTransitions947.gamma1_sq
#print axioms XuGap.NativePTransitions947.gamma2_sq
#print axioms XuGap.NativePTransitions947.gamma_anti
#print axioms XuGap.NativePTransitions947.diagonalRotation_zero
#print axioms XuGap.NativePTransitions947.diagonalRotation_add
#print axioms XuGap.NativePTransitions947.diagonalU_add
#print axioms XuGap.NativePTransitions947.diagonalU_zero
#print axioms XuGap.NativePTransitions947.diagonalU_pi
#print axioms XuGap.NativePTransitions947.theta_cocycle
#print axioms XuGap.NativePTransitions947.diagonalU_int
#print axioms XuGap.NativePTransitions947.diagonalU_twoPi_int
#print axioms XuGap.NativePTransitions947.Omega_cocycle
