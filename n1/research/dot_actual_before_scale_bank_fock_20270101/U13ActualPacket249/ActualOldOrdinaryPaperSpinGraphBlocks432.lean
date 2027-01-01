import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-! Literal old Paper.Step02 gamma and gammaFive matrices, source
restore-native/author-port/project/Paper/Step02.lean lines26–30.
The actual old occupied Bands symbol splits first two and last two
spin slots as in the original physical AF/AG. No Landau basis or
independent spin representation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryPaperGamma432 : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0,0,0,-I; 0,0,-I,0; 0,I,0,0; I,0,0,0], !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0],
    !![0,0,-I,0; 0,0,0,I; I,0,0,0; 0,-I,0,0], !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]]
def actualOldOrdinaryPaperGammaFive432 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]

def actualOldOrdinaryPlusSpin432(i:Fin 2):Fin 4:=⟨i.val,by omega⟩
def actualOldOrdinaryMinusSpin432(i:Fin 2):Fin 4:=⟨i.val+2,by omega⟩

def actualOldOrdinaryPaperGBlock432(v:Fin 4→ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
  ∑i:Fin 4,v i • actualOldOrdinaryPaperGamma432 i

def actualOldOrdinaryPaperGraphX432(v:Fin 4→ℂ):Matrix (Fin 2) (Fin 2) ℂ:=
  (-I:ℂ) • (actualOldOrdinaryPaperGBlock432 v).submatrix
    actualOldOrdinaryMinusSpin432 actualOldOrdinaryPlusSpin432

def actualOldOrdinaryPaperGraphY432(v:Fin 4→ℂ):Matrix (Fin 2) (Fin 2) ℂ:=
  (I:ℂ) • (actualOldOrdinaryPaperGBlock432 v).submatrix
    actualOldOrdinaryPlusSpin432 actualOldOrdinaryMinusSpin432

def actualOldOrdinaryPaperDot432(v:Fin 4→ℂ):ℂ:=∑i,v i*v i

theorem actualOldOrdinaryPaperGraphXY432(v:Fin 4→ℂ):
    actualOldOrdinaryPaperGraphX432 v*actualOldOrdinaryPaperGraphY432 v=
      actualOldOrdinaryPaperDot432 v • (1:Matrix (Fin 2) (Fin 2) ℂ):=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperGraphX432,actualOldOrdinaryPaperGraphY432,
      actualOldOrdinaryPaperGBlock432,actualOldOrdinaryPaperGamma432,
      actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,
      actualOldOrdinaryPaperDot432,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem actualOldOrdinaryPaperGraphYX432(v:Fin 4→ℂ):
    actualOldOrdinaryPaperGraphY432 v*actualOldOrdinaryPaperGraphX432 v=
      actualOldOrdinaryPaperDot432 v • (1:Matrix (Fin 2) (Fin 2) ℂ):=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperGraphX432,actualOldOrdinaryPaperGraphY432,
      actualOldOrdinaryPaperGBlock432,actualOldOrdinaryPaperGamma432,
      actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,
      actualOldOrdinaryPaperDot432,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem actualOldOrdinaryPaperGraphAdjoint432(v:Fin 4→ℂ)(hv:∀i,star (v i)=v i):
    (actualOldOrdinaryPaperGraphX432 v)ᴴ=actualOldOrdinaryPaperGraphY432 v:=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperGraphX432,actualOldOrdinaryPaperGraphY432,
      actualOldOrdinaryPaperGBlock432,actualOldOrdinaryPaperGamma432,
      actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,
      Fin.sum_univ_succ,hv] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphXY432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphYX432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphAdjoint432
