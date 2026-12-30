import SectorGap.AxisWords
import SectorGap.Reference

/-!
# The recovered leading matrix

No equality of space and time coefficients is used. The sign of the
determinant comes from the transposition of the two chiral columns.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Point LatticeDag.FieldNodes

namespace Leading

def diagonal (u : Leading) : Fin 6 → ℂ :=
  ![u.scalar,u.scalar,u.time,u.space,u.space,u.space]

def matrix (u : Leading) : Six :=
  Matrix.diagonal u.diagonal * Reference.swap

theorem determinant (u : Leading) :
    u.matrix.det = -(u.scalar ^ 2 * u.time * u.space ^ 3) := by
  have h : Reference.swap.det = -1 := by
    unfold Reference.swap
    rw [Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]
    simp
  rw [matrix, Matrix.det_mul, h, Matrix.det_diagonal]
  simp [diagonal,Fin.prod_univ_succ]
  ring

theorem value (u : Leading) (i j : Fin 6) :
    u.matrix i j = if Equiv.swap (0 : Fin 6) 1 i = j then u.diagonal i else 0 := by
  rw [matrix,Matrix.diagonal_mul]
  have e : Reference.swap i j = if Equiv.swap (0 : Fin 6) 1 i = j then 1 else 0 := by
    simp [Reference.swap,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,eq_comm]
  rw [e]
  split <;> simp

theorem block (u : Leading) (z : ℂ) : twoFour z * u.matrix = u.matrix * twoFour z := by
  ext i j
  simp only [twoFour,Matrix.mul_diagonal,Matrix.diagonal_mul,value]
  split
  · subst j
    fin_cases i <;> norm_num [Equiv.swap_apply_def] <;> ring
  · simp

theorem valid (u : Leading) {n : Names} (a : n.φ ∈ Label.dim 6)
    (b : n.φb ∈ Label.dim 6) (c : ∀ μ, n.R μ ∈ Label.dim 6) :
    Point.valid (list n) u.matrix := by
  refine ⟨?_,?_,block u⟩
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact c 0
    · exact c 1
    · exact c 2
    · exact c 3
  · rw [determinant]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ u.scalar_ne) u.time_ne) (pow_ne_zero _ u.space_ne))

end Leading

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Leading.determinant
#print axioms SectorGap.AxisTest.Leading.value
#print axioms SectorGap.AxisTest.Leading.block
#print axioms SectorGap.AxisTest.Leading.valid
