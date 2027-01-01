import NativeBound.Start
import NativeBound.Terminal

/-! Test each start block on the original finite homogeneous basis. This estimates the matrix before its triangular inversion. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem basis_cost (B : LevelFlow.Field d →ₗ[ℂ] Y) (x : LevelFlow.Field d) :
    ‖B x‖ ≤ (∑ k : Slot d, ‖B (basis d k)‖) * ‖x‖ := by
  conv_lhs => rw [← (basis d).sum_equivFun x]
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm (coordMap d x) i).trans (coord_norm d x).ge) (norm_nonneg _)

def readBlock (A : Start d) (i j : Menu true d) :=
  ReadingFit.entry A.level.tests.read A.level.columns i j

def rowExpense (A : Start d) (i : Menu true d) :=
  ∑ j : Menu true d, ∑ k : Slot (level j), ‖readBlock A i j (basis (level j) k)‖

def matrixExpense (A : Start d) := ∑ i : Menu true d, rowExpense A i

theorem row_ge (A : Start d) (i : Menu true d) :
    0 ≤ rowExpense A i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem matrix_ge (A : Start d) : 0 ≤ matrixExpense A :=
  Finset.sum_nonneg fun _ _ => row_ge _ _

theorem matrix_bound (A : Start d) (x : Inputs LevelFlow.Field true d) :
    ‖startMatrix A x‖ ≤ matrixExpense A * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (matrix_ge A) (norm_nonneg _))).mpr
  intro i
  have e : rowExpense A i ≤ matrixExpense A := Finset.single_le_sum
    (f := rowExpense A) (fun j _ => row_ge A j) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (norm_nonneg x))
  rw [startMatrix,matrix_sum,rowExpense,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (basis_cost (readBlock A i j) (x j)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x j)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))

end NativeBound

#print axioms NativeBound.basis_cost
#print axioms NativeBound.row_ge
#print axioms NativeBound.matrix_ge
#print axioms NativeBound.matrix_bound
