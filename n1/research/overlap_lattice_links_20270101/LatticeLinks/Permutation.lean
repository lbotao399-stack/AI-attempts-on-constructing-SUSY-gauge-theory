import SplitIndex.Trisect
import IndexFour.Statements

/-! Implement a change of slot order by a unitary rectangular matrix. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open IndexFour
open scoped Kronecker
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1AdjointAlgebraU01
open SplitIndex
namespace LatticeLinks

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def move (e : J ≃ I) : Matrix J I ℂ :=
  fun j i => if i = e j then 1 else 0

variable (e : J ≃ I)

omit [Fintype J] [DecidableEq J] in
theorem move_row {K : Type} (B : Matrix I K ℂ) (j : J) (k : K) :
    (move e * B) j k = B (e j) k := by
  simp [Matrix.mul_apply,move,ite_mul]

omit [Fintype I] [DecidableEq J] in
theorem move_col {K : Type} (A : Matrix K J ℂ) (k : K) (j : J) :
    (A * move e) k (e j) = A k j := by
  classical
  simp [Matrix.mul_apply,move,mul_ite,e.injective.eq_iff]

omit [Fintype J] in
theorem move_dst : move e * (move e)ᴴ = 1 := by
  ext i j
  rw [move_row,Matrix.conjTranspose_apply,Matrix.one_apply]
  simp [move]

theorem move_src : (move e)ᴴ * move e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv e).mp (move_dst e)

omit [DecidableEq J] in
theorem matrix_of_entries (A : Matrix J J ℂ) (B : Matrix I I ℂ)
    (h : ∀ x y, A x y = B (e x) (e y)) : A * move e = move e * B := by
  ext i j
  obtain ⟨k,rfl⟩ := e.surjective j
  rw [move_row,move_col,h]

end LatticeLinks

#print axioms LatticeLinks.move_row
#print axioms LatticeLinks.move_col
#print axioms LatticeLinks.move_dst
#print axioms LatticeLinks.move_src
#print axioms LatticeLinks.matrix_of_entries
