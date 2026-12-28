import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Tactic.FinCases

/-!
# Euclidean spin blocks for the half-overlap operator

Use the chiral two-by-two decomposition. In lexicographic order the
upper-right blocks are -i times the three Pauli matrices, then I.
The antiunitary structure uses the same real skew form in each chirality.
-/

noncomputable section
open Matrix Complex
open scoped Kronecker ComplexConjugate
namespace XuGap

abbrev CBlock (S : Type*) := Matrix S S ℂ
abbrev ChiralPair := Fin 2 × Fin 2

def barBlock {S : Type*} (A : CBlock S) : CBlock S := A.map conj

theorem barBlock_mul {S : Type*} [Fintype S] (A B : CBlock S) :
    barBlock (A * B) = barBlock A * barBlock B := by
  ext i j
  simp [barBlock, Matrix.mul_apply, map_sum]

theorem barBlock_star {S : Type*} (A : CBlock S) :
    barBlock (star A) = star (barBlock A) := by
  ext i j
  change conj (star (A j i)) = star (conj (A j i))
  rfl

theorem barBlock_one {S : Type*} [DecidableEq S] : barBlock (1 : CBlock S) = 1 := by
  ext i j
  simp [barBlock, Matrix.one_apply]

theorem tensorBar {S T : Type*} (A : CBlock S) (B : CBlock T) :
    barBlock (A ⊗ₖ B) = barBlock A ⊗ₖ barBlock B := by
  ext i j
  simp only [barBlock, Matrix.map_apply, kronecker_apply, kroneckerMap_apply, map_mul]

theorem tensorStar {S T : Type*} (A : CBlock S) (B : CBlock T) :
    star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  ext i j
  change star (A j.1 i.1 * B j.2 i.2) = star (A j.1 i.1) * star (B j.2 i.2)
  simp only [StarMul.star_mul, mul_comm]

theorem tensorNegLeft {S T : Type*} (A : CBlock S) (B : CBlock T) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j
  simp only [kronecker_apply, kroneckerMap_apply, Matrix.neg_apply, neg_mul]

theorem tensorNegRight {S T : Type*} (A : CBlock S) (B : CBlock T) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j
  simp only [kronecker_apply, kroneckerMap_apply, Matrix.neg_apply, mul_neg]

theorem tensorSubRight {S T : Type*} (A : CBlock S) (B D : CBlock T) :
    A ⊗ₖ (B - D) = A ⊗ₖ B - A ⊗ₖ D := by
  ext i j
  simp only [kronecker_apply, kroneckerMap_apply, Matrix.sub_apply, mul_sub]

def sigmaX : CBlock (Fin 2) := !![0,1; 1,0]
def sigmaY : CBlock (Fin 2) := !![0,-I; I,0]
def sigmaZ : CBlock (Fin 2) := !![1,0; 0,-1]
def skewTwo : CBlock (Fin 2) := !![0,1; -1,0]

def pauliSpin : Fin 3 → CBlock (Fin 2) := ![sigmaX, sigmaY, sigmaZ]

theorem pauliStar (a : Fin 3) : star (pauliSpin a) = pauliSpin a := by
  ext i j
  change star (pauliSpin a j i) = _
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSpin, sigmaX, sigmaY, sigmaZ, Complex.star_def]

theorem pauliSquare (a : Fin 3) : pauliSpin a * pauliSpin a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSpin, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem pauliSwap (a b : Fin 3) (h : a ≠ b) :
    pauliSpin a * pauliSpin b = -(pauliSpin b * pauliSpin a) := by
  fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | skip
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliSpin, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliSkew (a : Fin 3) :
    skewTwo * barBlock (pauliSpin a) = -(pauliSpin a * skewTwo) := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [barBlock, skewTwo, pauliSpin, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem skewTwoStar : star skewTwo = -skewTwo := by
  ext i j
  change star (skewTwo j i) = -skewTwo i j
  fin_cases i <;> fin_cases j <;> simp [skewTwo]

theorem skewTwoSquare : skewTwo * skewTwo = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem skewTwoBar : barBlock skewTwo = skewTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewTwo, barBlock]

theorem pauliBarX : barBlock sigmaX = sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX, barBlock]

theorem pauliBarY : barBlock sigmaY = -sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY, barBlock]

theorem pauliBarZ : barBlock sigmaZ = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ, barBlock]

end XuGap

#print axioms XuGap.barBlock_mul
#print axioms XuGap.barBlock_star
#print axioms XuGap.barBlock_one
#print axioms XuGap.tensorBar
#print axioms XuGap.tensorStar
#print axioms XuGap.tensorNegLeft
#print axioms XuGap.tensorNegRight
#print axioms XuGap.tensorSubRight
#print axioms XuGap.pauliStar
#print axioms XuGap.pauliSquare
#print axioms XuGap.pauliSwap
#print axioms XuGap.pauliSkew
#print axioms XuGap.skewTwoStar
#print axioms XuGap.skewTwoSquare
#print axioms XuGap.skewTwoBar
#print axioms XuGap.pauliBarX
#print axioms XuGap.pauliBarY
#print axioms XuGap.pauliBarZ
