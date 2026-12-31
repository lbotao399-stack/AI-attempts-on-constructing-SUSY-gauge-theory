import YM.CF.Lattice.Cliff
import Mathlib.Tactic
namespace ActualOriginalWardRead851
open YM.CF Complex
open scoped Matrix

noncomputable def sRead (mu : Fin 4) : Op SpinIdx :=
  gammaOp 0 * gammaOp 1 * gammaOp mu
noncomputable def tRead (mu : Fin 4) : Op SpinIdx :=
  if mu = 0 then gammaOp 1 else if mu = 1 then -gammaOp 0 else 0

theorem sReadWitness : sRead 2 0 2 = 1 := by
  norm_num [sRead, gammaOp, Matrix.mul_apply, Fin.sum_univ_succ, SpinIdx,
    show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl, Complex.I_mul_I]
  change Complex.I * (-Complex.I) = 1
  rw [mul_neg, Complex.I_mul_I, neg_neg]
theorem tReadZero : tRead 2 0 2 = 0 := by
  simp [tRead, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide]
theorem tReadWitness : tRead 0 1 2 = 1 := by
  unfold tRead
  rw [if_pos rfl]
  change (1:ℂ) = 1
  rfl

theorem actualTwoDerivativeReadIndependent (a b : ℂ)
    (h : ∀ mu i j, a * sRead mu i j + b * tRead mu i j = 0) :
    a = 0 ∧ b = 0 := by
  have ha := h 2 0 2
  rw [sReadWitness,tReadZero,mul_one,mul_zero,add_zero] at ha
  have hb := h 0 1 2
  rw [ha,zero_mul,tReadWitness,mul_one,zero_add] at hb
  exact ⟨ha,hb⟩

noncomputable def originalC : Op SpinIdx := -spinJ * grading
noncomputable def pPlus : Op SpinIdx := !![1,0,0,0;0,1,0,0;0,0,0,0;0,0,0,0]
noncomputable def pMinus : Op SpinIdx := !![0,0,0,0;0,0,0,0;0,0,1,0;0,0,0,1]

theorem originalCSquare : originalC * originalC = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [originalC,spinJ,grading,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,SpinIdx]

theorem originalContactPPlus : (-originalC) * originalC * pPlus = pPlus := by
  rw [neg_mul,originalCSquare,neg_neg,one_mul]
theorem originalContactPMinus : (-originalC) * originalC * pMinus = pMinus := by
  rw [neg_mul,originalCSquare,neg_neg,one_mul]

theorem oppositeContactZero : pPlus * pMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pPlus,pMinus,Matrix.mul_apply,Fin.sum_univ_succ,SpinIdx]
end ActualOriginalWardRead851
#print axioms ActualOriginalWardRead851.actualTwoDerivativeReadIndependent
#print axioms ActualOriginalWardRead851.originalCSquare
#print axioms ActualOriginalWardRead851.originalContactPPlus
#print axioms ActualOriginalWardRead851.originalContactPMinus
#print axioms ActualOriginalWardRead851.oppositeContactZero
