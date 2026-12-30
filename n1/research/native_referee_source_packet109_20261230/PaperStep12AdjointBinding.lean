import PaperStep12ActualAnnularTrace
import Mathlib.Tactic.FinCases

/-! The C_A source is the same native fundamental Pauli basis,
not an arbitrary real three-by-three matrix with a chosen trace. -/
noncomputable section
open Matrix Complex
open scoped BigOperators
namespace Paper.Step12AdjointBinding
open Paper.Step12ActualAnnularTrace

def basisX (i:Fin 3):Matrix (Fin 2) (Fin 2) ℂ :=
 if i=0 then X1 else if i=1 then X2 else X3

theorem actual_adjoint_column (j:Fin 3):
    X3*basisX j-basisX j*X3 =
      ∑ i:Fin 3,((adjX3 i j:ℝ):ℂ) • basisX i := by
  have h20:(2:Fin 3)≠0:=by decide
  have h21:(2:Fin 3)≠1:=by decide
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [basisX,adjX3,X1,X2,X3,Fin.sum_univ_three,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.I_mul_I,h20,h21,Ne.symm h20,Ne.symm h21] <;> ring

theorem actual_metric_basis (i j:Fin 3):
    -(Matrix.trace (basisX i*basisX j)).re/2=if i=j then 1 else 0 := by
  have h20:(2:Fin 3)≠0:=by decide
  have h21:(2:Fin 3)≠1:=by decide
  fin_cases i <;> fin_cases j <;>
    norm_num [basisX,X1,X2,X3,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.I_mul_I,h20,h21,Ne.symm h20,Ne.symm h21]

end Paper.Step12AdjointBinding
#print axioms Paper.Step12AdjointBinding.actual_adjoint_column
#print axioms Paper.Step12AdjointBinding.actual_metric_basis
