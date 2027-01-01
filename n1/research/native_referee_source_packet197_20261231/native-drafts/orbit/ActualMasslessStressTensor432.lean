import ActualLowExteriorRate432
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Exact actual low stress massless little-group tensor.
Coordinates (k,l,e1,e2) with k·l=1. The two null rotation generators
fix k, send l to e_i, e_i to -k. Conservation contracts with k,
which is the l-coordinate covector. This leaves only k⊗k. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Matrix
noncomputable section

def lowNullN1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,0,-1,0;0,0,0,0;0,1,0,0;0,0,0,0]
def lowNullN2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,0,0,-1;0,0,0,0;0,0,0,0;0,1,0,0]

/-- Actual Lorentz-covariant positive stress massless quotient
satisfies these invariance equations after the unipotent
little-group action is unitary and therefore trivial. The exact
finite tensor classification requires no covariance at higher
field labels and no assumption massless states absent. -/
theorem actualMasslessStressOnlyHessian
    (S : Matrix (Fin 4) (Fin 4) ℂ)
    (hs : ∀ i j,S i j=S j i)
    (h1 : lowNullN1*S+S*lowNullN1ᵀ=0)
    (h2 : lowNullN2*S+S*lowNullN2ᵀ=0)
    (htrans : ∀ j,S 1 j=0) :
    S = !![S 0 0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0] := by
  have he1 (i j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ=>M i j) h1
  have he2 (i j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ=>M i j) h2
  have h01 : S 0 1=0 := (hs 0 1).trans (htrans 0)
  have h02 : S 0 2=0 := by
    have h := he1 0 0
    simp [lowNullN1,Matrix.mul_apply,Fin.sum_univ_four] at h
    have hs' := hs 2 0
    linear_combination -(1/2:ℂ)*h-(1/2:ℂ)*hs'
  have h03 : S 0 3=0 := by
    have h := he2 0 0
    simp [lowNullN2,Matrix.mul_apply,Fin.sum_univ_four] at h
    have hs' := hs 3 0
    linear_combination -(1/2:ℂ)*h-(1/2:ℂ)*hs'
  have h22 : S 2 2=0 := by
    simpa [lowNullN1,Matrix.mul_apply,Fin.sum_univ_four,h01] using he1 0 2
  have h33 : S 3 3=0 := by
    simpa [lowNullN2,Matrix.mul_apply,Fin.sum_univ_four,h01] using he2 0 3
  have h23 : S 2 3=0 := by
    have h := he1 0 3
    simp [lowNullN1,Matrix.mul_apply,Fin.sum_univ_four] at h
    exact h
  have h10 := htrans 0
  have h11 := htrans 1
  have h12 := htrans 2
  have h13 := htrans 3
  have h20 := (hs 2 0).trans h02
  have h21 := (hs 2 1).trans h12
  have h30 := (hs 3 0).trans h03
  have h31 := (hs 3 1).trans h13
  have h32 := (hs 3 2).trans h23
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01,h02,h03,h10,h11,h12,h13,
    h20,h21,h22,h23,h30,h31,h32,h33]

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualMasslessStressOnlyHessian
