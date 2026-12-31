import Paper.Symmetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Actual author Paper spin and color vertex constants for the
one-Majorana screening annulus. The literal gamma and adjoint
derivative definitions are used. Native candidate, unreplayed. -/
noncomputable section
namespace Paper
open Matrix Complex
open scoped Matrix BigOperators

def actualMajoranaAnnulusSpinRow432 (i:Fin 4):Matrix (Fin 2) (Fin 4) ℂ:=
  fun a b=>Complex.I*gamma i (Fin.castAdd 2 a) b

def actualMajoranaAnnulusProduct432 (a n:Fin 4):Matrix (Fin 2) (Fin 2) ℂ:=
  actualMajoranaAnnulusSpinRow432 a*(actualMajoranaAnnulusSpinRow432 n)ᴴ

theorem actualMajoranaAnnulusClifford432 (a n:Fin 4):
    actualMajoranaAnnulusProduct432 a n+actualMajoranaAnnulusProduct432 n a=
      if a=n then (2:ℂ)•(1:Matrix (Fin 2) (Fin 2) ℂ) else 0:=by
  ext i j
  fin_cases a <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualMajoranaAnnulusProduct432,actualMajoranaAnnulusSpinRow432,
      gamma,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_four,
      Matrix.one_apply,Complex.mul_re,Complex.mul_im,Complex.conj_I]

theorem actualMajoranaAnnulusProductUnitary432 (a n:Fin 4):
    actualMajoranaAnnulusProduct432 a n*(actualMajoranaAnnulusProduct432 a n)ᴴ=1:=by
  ext i j
  fin_cases a <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualMajoranaAnnulusProduct432,actualMajoranaAnnulusSpinRow432,
      gamma,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_four,
      Fin.sum_univ_two,Matrix.one_apply,Complex.mul_re,Complex.mul_im,Complex.conj_I]

def actualMajoranaAnnulusVertexNumerator432 (a n:Fin 4)(x q:ℝ):
    Matrix (Fin 2) (Fin 2) ℂ:=
  ((2*x:ℝ):ℂ)•1+(q:ℂ)•actualMajoranaAnnulusProduct432 a n

theorem actualMajoranaAnnulusSpinTrace432 (a n:Fin 4)(x q:ℝ):
    (Matrix.trace (actualMajoranaAnnulusVertexNumerator432 a n x q*
      (actualMajoranaAnnulusVertexNumerator432 a n x q)ᴴ)).re=
      2*(4*x^2+q^2+(if a=n then 4*x*q else 0)):=by
  fin_cases a <;> fin_cases n <;>
    norm_num [actualMajoranaAnnulusVertexNumerator432,actualMajoranaAnnulusProduct432,
      actualMajoranaAnnulusSpinRow432,gamma,Matrix.trace,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Matrix.one_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.conj_I,Complex.conj_ofReal] <;> ring

def actualMajoranaAnnulusColor432 (c:Fin 3):Matrix (Fin 3) (Fin 3) ℂ:=
  (-Complex.I)•ad (Complex.I•pauli c)

theorem actualMajoranaAnnulusColorTrace432 (c:Fin 3):
    Matrix.trace (actualMajoranaAnnulusColor432 c*actualMajoranaAnnulusColor432 c)=8:=by
  fin_cases c <;>
    norm_num [actualMajoranaAnnulusColor432,ad,pauli,Matrix.trace,
      Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring

/-- One-Majorana later direction coefficient, after the original
two-real-phase transverse/longitudinal subtraction and normalized
sphere moments (proved in the matching analytic source note). -/
def actualMajoranaAnnulusAngularCoefficient432 (c:Fin 3):ℝ:=
  (Matrix.trace (actualMajoranaAnnulusColor432 c*actualMajoranaAnnulusColor432 c)).re*
    (16/24-16/8+8/4)

theorem actualMajoranaAnnulusLogValue432 (c:Fin 3):
    actualMajoranaAnnulusAngularCoefficient432 c/(8*Real.pi^2)=2/(3*Real.pi^2):=by
  unfold actualMajoranaAnnulusAngularCoefficient432
  rw [actualMajoranaAnnulusColorTrace432]
  norm_num
  field_simp [Real.pi_ne_zero] <;> ring

end Paper
#print axioms Paper.actualMajoranaAnnulusClifford432
#print axioms Paper.actualMajoranaAnnulusSpinTrace432
#print axioms Paper.actualMajoranaAnnulusColorTrace432
#print axioms Paper.actualMajoranaAnnulusLogValue432
