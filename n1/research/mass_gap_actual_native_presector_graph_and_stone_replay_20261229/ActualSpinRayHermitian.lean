import XuGap.SpinRay
import XuGap.HookDirections
noncomputable section
open scoped ComplexConjugate
namespace XuGap
/-- Hermitian position chart dual to the lower Pauli momentum chart in
spinSymbol. The +i in the upper off-diagonal is intentional. -/
def actualPosHermitian (x:Momentum) : Fin 2→Fin 2→ℂ:=
  fun i j=>if i=0 then
    if j=0 then (x 0:ℂ)+x 3 else (x 1:ℂ)+Complex.I*x 2
  else if j=0 then (x 1:ℂ)-Complex.I*x 2 else (x 0:ℂ)-x 3
theorem actualPosHermitian_injective:Function.Injective actualPosHermitian:=by
  intro x y h
  have h00:=congrFun (congrFun h (0:Fin 2)) (0:Fin 2)
  have h01:=congrFun (congrFun h (0:Fin 2)) (1:Fin 2)
  have h11:=congrFun (congrFun h (1:Fin 2)) (1:Fin 2)
  simp only [actualPosHermitian,if_true,if_false,Fin.isValue,one_ne_zero] at h00 h01 h11
  have a:=congrArg Complex.re h00
  have b:=congrArg Complex.re h11
  have c:=congrArg Complex.re h01
  have d:=congrArg Complex.im h01
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,add_zero,Complex.add_im] at a b c d
  ext i
  fin_cases i
  · change x 0=y 0; linarith
  · change x 1=y 1; linarith
  · change x 2=y 2; linarith
  · change x 3=y 3; linarith
theorem actualPosHermitian_spinRay (u:WeylPair) (i j:Fin 2):
    actualPosHermitian (spinRay u) i j=2*u i*conj (u j):=by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [actualPosHermitian,spinRay,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring
theorem actualSpinMatrix_apply (B:Module.End ℂ WeylPair) (u:WeylPair) (i:Fin 2):
    B u i=B (spinUnit 0) i*u 0+B (spinUnit 1) i*u 1:=by
  have h:u=u 0 • spinUnit 0+u 1 • spinUnit 1:=by
    ext j
    fin_cases j <;> simp [spinUnit,Pi.single_apply]
  conv_lhs=>rw [h]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem actualSpinRay_of_hermitian (M:Momentum≃ₗ[ℝ]Momentum) (B:Module.End ℂ WeylPair)
    (h:∀ x i j,actualPosHermitian (M x) i j=
      ∑ a:Fin 2,∑ b:Fin 2,B (spinUnit a) i*actualPosHermitian x a b*conj (B (spinUnit b) j))
    (u:WeylPair):M (spinRay u)=spinRay (B u):=by
  apply actualPosHermitian_injective
  funext i j
  rw [h,actualPosHermitian_spinRay,actualSpinMatrix_apply B u i,actualSpinMatrix_apply B u j]
  simp only [Fin.sum_univ_two,actualPosHermitian_spinRay,map_add,map_mul]
  ring
#print axioms XuGap.actualPosHermitian_injective
#print axioms XuGap.actualPosHermitian_spinRay
#print axioms XuGap.actualSpinMatrix_apply
#print axioms XuGap.actualSpinRay_of_hermitian
end XuGap
