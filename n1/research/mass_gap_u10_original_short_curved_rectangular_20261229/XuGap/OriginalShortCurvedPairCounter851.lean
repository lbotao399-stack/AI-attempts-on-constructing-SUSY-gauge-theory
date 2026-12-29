import XuGap.OriginalShortCurvedProjected851
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
abbrev DMat851:=Matrix (Fin 2) (Fin 2) ℂ
def originalShortCounterP851:DMat851:=!![1,0;0,0]
def originalShortCounterB851 (c:ℂ):DMat851:=!![1,0;c,1]
/-- A displaced rank-one occupied input with the actual plus-bra
compressed inverse has M=B P; for nonzero displacement M−P is
not the physical projected pair. -/
theorem originalShortCurvedCounter851 (c:ℂ)(hc:c≠0):
    let P:=originalShortCounterP851
    let M:=originalShortCounterB851 c*P
    P*M*(1-P)=0 ∧ M-P≠0:=by
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [originalShortCounterB851,originalShortCounterP851,Matrix.mul_apply,Fin.sum_univ_two]
  · intro h
    have he:=congrArg (fun A:DMat851=>A 1 0) h
    apply hc
    simpa [originalShortCounterB851,originalShortCounterP851,Matrix.mul_apply,Fin.sum_univ_two] using he
#print axioms originalShortCurvedCounter851
end
end XuGap.NativeSchwartz
