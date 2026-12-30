import Mathlib
namespace XuGap.ActualSameWJointSpin851
open MvPolynomial
noncomputable section
abbrev SpinPoly := MvPolynomial (Fin 4) ℂ
def v00 : SpinPoly := X 0
def v01 : SpinPoly := X 1
def v10 : SpinPoly := X 2
def v11 : SpinPoly := X 3
theorem actualTwoSpinorDetNeZero :
    v00 * v11 - v01 * v10 ≠ 0 := by
  intro h
  let a : Fin 4 → ℂ := fun i => if i=0 ∨ i=3 then 1 else 0
  have he := congrArg (eval a) h
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  norm_num [v00,v01,v10,v11,a,h10,h13,h20,h23] at he
theorem actualTwoHighestSlotJointKernel (A B : SpinPoly)
    (h0 : v00*A+v01*B=0) (h1 : v10*A+v11*B=0) :
    A=0 ∧ B=0 := by
  have hA : (v00*v11-v01*v10)*A=0 := by
    calc
      _ = v11*(v00*A+v01*B)-v01*(v10*A+v11*B) := by ring
      _ = 0 := by rw [h0,h1]; ring
  have hB : (v00*v11-v01*v10)*B=0 := by
    calc
      _ = v00*(v10*A+v11*B)-v10*(v00*A+v01*B) := by ring
      _ = 0 := by rw [h0,h1]; ring
  exact ⟨(mul_eq_zero.mp hA).resolve_left actualTwoSpinorDetNeZero,
    (mul_eq_zero.mp hB).resolve_left actualTwoSpinorDetNeZero⟩
end
end XuGap.ActualSameWJointSpin851
#print axioms XuGap.ActualSameWJointSpin851.actualTwoSpinorDetNeZero
#print axioms XuGap.ActualSameWJointSpin851.actualTwoHighestSlotJointKernel
