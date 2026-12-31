import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact lexical Paper.Space, Paper.pauli, flip, quaternion,
SL2, IsConj from the pinned paper/target and #2330.
Actual reflection calculation copied; standalone semantic extraction
only, not strict full #2330 dependency replay. -/
namespace ActualQuaternionReflectionValidation
open Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev SL2 := SpecialLinearGroup (Fin 2) ℂ
def IsConj (A B : SL2) : Prop := B.val = A.val.map conj
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0,1;1,0],!![0,-Complex.I;Complex.I,0],!![1,0;0,-1]]
def flip (y : Space) : Space := y - (2 * y 3) • EuclideanSpace.single 3 1
def quaternion (y : Space) : Matrix (Fin 2) (Fin 2) ℂ :=
  (y 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - I • ∑ i : Fin 3, (y i.castSucc : ℂ) • pauli i


theorem actualQuaternionFlip (y : Space) :
    quaternion (flip y)=-(quaternion y)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternion,flip,pauli,Fin.sum_univ_three,
      Matrix.conjTranspose_apply] <;> ring

/-- If the target rotation pair turns y into z, reflecting
the transformed point gives the turned reflected point with
pair (conj B,conj A), exactly the target IsConj ordering. -/
theorem actualQuaternionReflectTurn (A B A' B' : SL2)
    (hA : IsConj B A') (hB : IsConj A B') (y z : Space)
    (h : quaternion z=A.val*quaternion y*B.valᵀ) :
    quaternion (flip z)=A'.val*quaternion (flip y)*B'.valᵀ := by
  rw [actualQuaternionFlip,actualQuaternionFlip,h,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  change A'.val=B.val.map (starRingEnd ℂ) at hA
  change B'.val=A.val.map (starRingEnd ℂ) at hB
  rw [hA,hB]
  have hBT : (B.valᵀ)ᴴ=B.val.map (starRingEnd ℂ) := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hAT : (A.val.map (starRingEnd ℂ))ᵀ=A.valᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hBT,hAT]
  simp [mul_assoc]

end
end ActualQuaternionReflectionValidation
#print axioms ActualQuaternionReflectionValidation.actualQuaternionFlip
#print axioms ActualQuaternionReflectionValidation.actualQuaternionReflectTurn
