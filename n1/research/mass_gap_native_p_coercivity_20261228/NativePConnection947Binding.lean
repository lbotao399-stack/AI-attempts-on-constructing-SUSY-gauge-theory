import XuGap.NativePTransitions947
namespace XuGap.NativePConnection947Binding
noncomputable section
open scoped Matrix
open XuGap.NativePTransitions947

def sigma3 : Mat:=!![1,0;0,-1]
def baseA (x v:Vec):Mat:=
  ((Real.pi*(x 0*v 1+2*x 2*v 3):ℝ):ℂ) • sigma3

theorem theta_line (k:Shift) (x v:Vec) (t:ℝ):
    theta k (fun i=>x i+t*v i)=theta k x+t*theta k v:=by
  unfold theta
  ring

theorem exp_linear_real (a b:ℂ):
    HasDerivAt (fun t:ℝ=>Complex.exp (a+b*(t:ℂ))) (Complex.exp a*b) 0 := by
  have h:HasDerivAt (fun z:ℂ=>a+b*z) b 0:=by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul b).const_add a
  have he:=h.cexp.comp_ofReal
  simpa using he

/-- Entrywise actual directional derivative of the fundamental
transition at x, with no missing i or factor of two. -/
def omegaDerivative (k:Shift) (x v:Vec):Mat:=
  (Complex.I*(theta k v:ℂ)) • (sigma3*diagonalRotation (theta k x))

theorem diagonal_transition_deriv (k:Shift) (x v:Vec) (i j:Fin 2):
    HasDerivAt
      (fun t:ℝ=>diagonalRotation (theta k (fun μ=>x μ+t*v μ)) i j)
      (omegaDerivative k x v i j) 0 := by
  fin_cases i <;> fin_cases j
  · have he:=exp_linear_real (Complex.I*(theta k x:ℂ)) (Complex.I*(theta k v:ℂ))
    convert he using 1
    · funext t
      simp [diagonalRotation,Matrix.diagonal,theta_line,Complex.ofReal_add,Complex.ofReal_mul]
      congr 1
      ring_nf
    · simp [omegaDerivative,sigma3,diagonalRotation,Matrix.diagonal,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]
      ring_nf
  · simpa [diagonalRotation,Matrix.diagonal,omegaDerivative,sigma3,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]
      using (hasDerivAt_const (c:=(0:ℂ)) (x:=(0:ℝ)))
  · simpa [diagonalRotation,Matrix.diagonal,omegaDerivative,sigma3,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]
      using (hasDerivAt_const (c:=(0:ℂ)) (x:=(0:ℝ)))
  · have he:=exp_linear_real (-Complex.I*(theta k x:ℂ)) (-Complex.I*(theta k v:ℂ))
    convert he using 1
    · funext t
      simp [diagonalRotation,Matrix.diagonal,theta_line,Complex.ofReal_add,Complex.ofReal_mul]
      congr 1
      ring_nf
    · simp [omegaDerivative,sigma3,diagonalRotation,Matrix.diagonal,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]
      ring

theorem baseA_shift (k:Shift) (x v:Vec):
    baseA (shiftVec k x) v=baseA x v+(theta k v:ℂ) • sigma3:=by
  unfold baseA shiftVec theta
  rw [←add_smul]
  congr 1
  push_cast
  ring

theorem sigma3_diag_commute (t:ℝ):
    sigma3*diagonalRotation t=diagonalRotation t*sigma3:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma3,diagonalRotation,Matrix.diagonal,Matrix.mul_apply,Fin.sum_univ_two]

theorem diagonal_inverse (t:ℝ):diagonalRotation t*diagonalRotation (-t)=1:=by
  rw [←diagonalRotation_add,add_neg_cancel,diagonalRotation_zero]

/-- Hermitian connection convention ∇=d−i ad A:
A(x+k)(v)=Ω A(x)(v) Ω⁻¹−i(dΩ(v))Ω⁻¹, exact for original
m12=1,m34=2 and every integer cover shift. -/
theorem actual_hermitian_transition (k:Shift) (x v:Vec):
    baseA (shiftVec k x) v =
      diagonalRotation (theta k x)*baseA x v*diagonalRotation (-theta k x)
      + (-Complex.I) • (omegaDerivative k x v*diagonalRotation (-theta k x)) := by
  have hcomm : diagonalRotation (theta k x)*baseA x v=
      baseA x v*diagonalRotation (theta k x):=by
    unfold baseA
    rw [Matrix.mul_smul,Matrix.smul_mul,sigma3_diag_commute]
  rw [baseA_shift,hcomm,mul_assoc,diagonal_inverse,mul_one]
  unfold omegaDerivative
  rw [Matrix.smul_mul,mul_assoc,diagonal_inverse,mul_one,smul_smul]
  congr 1
  rw [show -Complex.I*(Complex.I*(theta k v:ℂ))=(theta k v:ℂ) by
    rw [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]]


/-- Exact affine connection variation in a real tangent direction. -/
theorem baseA_line (x u v:Vec) (t:ℝ):
    baseA (fun i=>x i+t*u i) v=baseA x v+t • baseA u v:=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [baseA,sigma3,Matrix.smul_apply,Complex.real_smul] <;> ring_nf

theorem baseA_commute (x u v:Vec):
    baseA x u*baseA x v=baseA x v*baseA x u:=by
  unfold baseA
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  ring

/-- F=dA−i[A,A] for the original Hermitian convention. Its only
nonzero basic-plane values are πσ3 and 2πσ3. -/
def baseCurvature (x u v:Vec):Mat:=
  baseA u v-baseA v u+(-Complex.I) • (baseA x u*baseA x v-baseA x v*baseA x u)

theorem baseCurvature_value (x u v:Vec):
    baseCurvature x u v =
      ((Real.pi*(u 0*v 1-v 0*u 1+2*(u 2*v 3-v 2*u 3)):ℝ):ℂ) • sigma3:=by
  unfold baseCurvature
  rw [baseA_commute,sub_self,smul_zero,add_zero]
  unfold baseA
  rw [←sub_smul]
  congr 1
  push_cast
  ring

#print axioms XuGap.NativePConnection947Binding.theta_line
#print axioms XuGap.NativePConnection947Binding.exp_linear_real
#print axioms XuGap.NativePConnection947Binding.diagonal_transition_deriv
#print axioms XuGap.NativePConnection947Binding.baseA_shift
#print axioms XuGap.NativePConnection947Binding.sigma3_diag_commute
#print axioms XuGap.NativePConnection947Binding.diagonal_inverse
#print axioms XuGap.NativePConnection947Binding.actual_hermitian_transition
#print axioms XuGap.NativePConnection947Binding.baseA_line
#print axioms XuGap.NativePConnection947Binding.baseA_commute
#print axioms XuGap.NativePConnection947Binding.baseCurvature_value
end
end XuGap.NativePConnection947Binding
