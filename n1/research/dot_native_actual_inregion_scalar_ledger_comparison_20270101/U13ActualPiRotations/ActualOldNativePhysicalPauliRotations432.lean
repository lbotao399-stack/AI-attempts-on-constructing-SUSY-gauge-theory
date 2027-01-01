import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Tactic
/-! The actual old ordered i-Pauli color basis gives genuine SU(2)
half-turns. Adjoint sign action is evaluated in those exact physical
colors; there is no arbitrary O(3) rotation or separate fitted basis. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
theorem actualOldNativeColorBasisSpecial432(a:Fin 3):
    colorBasis a∈Matrix.specialUnitaryGroup (Fin 2) ℂ:=by
  refine ⟨?_,?_⟩
  · change colorBasis a∈Matrix.unitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      norm_num [colorBasis,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply]
  · fin_cases a <;> norm_num [colorBasis,Matrix.det_fin_two]

def actualOldNativePhysicalPauliHalfTurn432(a:Fin 3):SU2:=
  Classical.choose (XuGap.ActualSU2HaarU01.mat_surjective_special _ (actualOldNativeColorBasisSpecial432 a))
theorem actualOldNativePhysicalPauliHalfTurnFund432(a:Fin 3):
    fundamental (actualOldNativePhysicalPauliHalfTurn432 a)=colorBasis a:=
  Classical.choose_spec (XuGap.ActualSU2HaarU01.mat_surjective_special _ (actualOldNativeColorBasisSpecial432 a))
theorem actualOldNativePhysicalPauliHalfTurnAdj432(a c d:Fin 3):
    adjColor (actualOldNativePhysicalPauliHalfTurn432 a) c d=
      if c=d then (if a=c then 1 else -1) else 0:=by
  unfold adjColor
  rw [actualOldNativePhysicalPauliHalfTurnFund432]
  rw [show star (colorBasis a)=(colorBasis a)ᴴ from rfl]
  fin_cases a <;> fin_cases c <;> fin_cases d <;>
    norm_num [colorBasis,traceReal,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecMul,dotProduct,Matrix.conjTranspose_apply,Complex.mul_re,Complex.mul_im]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorBasisSpecial432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliHalfTurnAdj432
