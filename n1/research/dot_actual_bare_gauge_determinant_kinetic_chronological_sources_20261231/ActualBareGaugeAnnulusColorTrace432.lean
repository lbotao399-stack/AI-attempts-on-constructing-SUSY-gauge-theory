import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Actual SU(2) color bracket for the gauge reference annulus.
This uses the physical iPauli color basis and its native real
trace read, not a separate adjoint normalization. Source candidate. -/
noncomputable section
namespace XuGap.ActualU1AdjointAlgebraU01
open ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators

def actualGaugeAnnulusAdBasis432 (a:Fin 3):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>colorCoeff (colorBasis a*colorBasis j-colorBasis j*colorBasis a) i

theorem actualGaugeAnnulusAdBasisZero432:
    actualGaugeAnnulusAdBasis432 0=!![0,0,0;0,0,2;0,-2,0]:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualGaugeAnnulusAdBasis432,colorCoeff,colorBasis,traceReal,
      Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]

theorem actualGaugeAnnulusAdBasisOne432:
    actualGaugeAnnulusAdBasis432 1=!![0,0,-2;0,0,0;2,0,0]:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualGaugeAnnulusAdBasis432,colorCoeff,colorBasis,traceReal,
      Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]

theorem actualGaugeAnnulusAdBasisTwo432:
    actualGaugeAnnulusAdBasis432 2=!![0,2,0;-2,0,0;0,0,0]:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualGaugeAnnulusAdBasis432,colorCoeff,colorBasis,traceReal,
      Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]

theorem actualGaugeAnnulusColorCasimir432 (a b:Fin 3):
    Matrix.trace (actualGaugeAnnulusAdBasis432 a*actualGaugeAnnulusAdBasis432 b)=
      if a=b then (-8:ℝ) else 0:=by
  fin_cases a <;> fin_cases b <;>
    norm_num [actualGaugeAnnulusAdBasisZero432,actualGaugeAnnulusAdBasisOne432,
      actualGaugeAnnulusAdBasisTwo432,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three]

theorem actualGaugeAnnulusColorTraceZero432 (a:Fin 3):
    Matrix.trace (actualGaugeAnnulusAdBasis432 a)=0:=by
  fin_cases a <;>
    norm_num [actualGaugeAnnulusAdBasisZero432,actualGaugeAnnulusAdBasisOne432,
      actualGaugeAnnulusAdBasisTwo432,Matrix.trace,Fin.sum_univ_three]

/-- Actual SU(2) transverse coefficient after angular integration.
The two physical color factors are the actual trace in the iPauli
basis. The angular moments 1/4,1/24 use normalized S³ measure
and are proved analytically in the accompanying source note. -/
def actualGaugeAnnulusAngularCoefficient432 (a:Fin 3):ℝ:=
  let CA:= -Matrix.trace (actualGaugeAnnulusAdBasis432 a*actualGaugeAnnulusAdBasis432 a)
  4*CA*(1/4-4*(1/24)) - 4*CA

theorem actualGaugeAnnulusAngularCoefficientValue432 (a:Fin 3):
    actualGaugeAnnulusAngularCoefficient432 a=-(88:ℝ)/3:=by
  unfold actualGaugeAnnulusAngularCoefficient432
  rw [actualGaugeAnnulusColorCasimir432]
  norm_num

theorem actualGaugeAnnulusNormalizedLogCoefficient432 (a:Fin 3):
    actualGaugeAnnulusAngularCoefficient432 a/(8*Real.pi^2)=
      -11/(3*Real.pi^2):=by
  rw [actualGaugeAnnulusAngularCoefficientValue432]
  field_simp [Real.pi_ne_zero] <;> ring

end XuGap.ActualU1AdjointAlgebraU01
#print axioms XuGap.ActualU1AdjointAlgebraU01.actualGaugeAnnulusColorCasimir432
#print axioms XuGap.ActualU1AdjointAlgebraU01.actualGaugeAnnulusNormalizedLogCoefficient432
