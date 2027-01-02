import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Matrix Complex
open scoped Matrix

/-- Same explicit adjoint-coordinate matrix as Paper.Link01.basis. -/
noncomputable def adjBasis (r : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-(1/2)*r,(Complex.I/2)*r,0;0,0,1;(1/2)*r,(Complex.I/2)*r,0]

/-- Same symmetric bilinear form as native SU.Pair.pairing. -/
def adjPairing : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,0,1;0,-1,0;1,0,0]

/-- The native constant quaternionic donor spinJ ⊗ pairing becomes
minus spinJ ⊗ identity in the literal Pauli basis. -/
theorem adj_pairing_transform (r : ℂ) (hr : star r=r) (hs : r^2=2) :
    (adjBasis r)ᴴ * adjPairing * (adjBasis r).map star =
      -(1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hr' : (starRingEnd ℂ) r = r := hr
  have htwo : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjBasis,adjPairing,Matrix.mul_apply,Fin.sum_univ_three,Matrix.conjTranspose_apply,
      Complex.star_def,hr'] <;> (try rw [htwo]; try ring)
  · calc
      _ = -(r^2/2) := by ring
      _ = _ := by rw [hs]; norm_num
  · calc
      _ = Complex.I^2*r^2/2 := by ring
      _ = _ := by rw [Complex.I_sq,hs]; norm_num

#print axioms adj_pairing_transform
