import SplitIndex.Stack

/-! Multiplication on the left permutes the child rows and commutes with every copied matrix. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

def rows (π : Equiv.Perm P) : Full P I :=
  blockShift π (fun _ => 1)

theorem rows_left (π : Equiv.Perm P) :
    star (rows (I:=I) π) * rows π = 1 :=
  blockShift_unitaryL _ _ (by simp)

theorem rows_right (π : Equiv.Perm P) :
    rows (I:=I) π * star (rows π) = 1 :=
  blockShift_unitaryR _ _ (by simp)

theorem rows_one : rows (I:=I) (1 : Equiv.Perm P) = 1 :=
  blockShift_one

theorem rows_mul (π τ : Equiv.Perm P) :
    rows (I:=I) π * rows τ = rows (τ * π) := by
  rw [rows,rows,blockShift_mul,rows,Equiv.Perm.mul_def]
  simp

theorem rows_swap (x y : P) :
    star (rows (I:=I) (Equiv.swap x y)) = rows (Equiv.swap x y) := by
  rw [rows,blockShift_star]
  simp

theorem rows_diag (π : Equiv.Perm P) (A : P → Matrix I I ℂ) :
    rows π * diag A = blockShift π (fun j => A (π j)) := by
  rw [rows,diag,blockShift_mul]
  simp

theorem rows_commute (π : Equiv.Perm P) (A : Matrix I I ℂ) :
    Commute (rows π) (diag (fun _ => A)) := by
  unfold Commute SemiconjBy
  rw [rows_diag,diag,rows,blockShift_mul]
  simp

end SplitIndex

#print axioms SplitIndex.rows_left
#print axioms SplitIndex.rows_right
#print axioms SplitIndex.rows_one
#print axioms SplitIndex.rows_mul
#print axioms SplitIndex.rows_swap
#print axioms SplitIndex.rows_diag
#print axioms SplitIndex.rows_commute
