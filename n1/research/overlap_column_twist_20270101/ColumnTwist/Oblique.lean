import ColumnTwist.Pair
import ColumnTwist.Band
import TwistedVacuum.Occupation

/-! The oriented, undivided contraction. The row indexed by the removal comes first in the matrix. Transposing the two letters gives the opposite sign and the CAR contact. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def rawPair (r : State Q) (K : Mat (State Q)) : Mat Q :=
  fun j i => (act true i * act false j * K) r r

theorem row_pair (r : State Q) (K : Mat (State Q)) (x y : Q → ℂ) :
    (row true x * row false y * K) r r = y ⬝ᵥ (rawPair r K) *ᵥ x := by
  simp only [row,Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,rawPair,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem row_car (x y : Q → ℂ) :
    row true x * row false y + row false y * row true x =
      (y ⬝ᵥ x) • (1 : Mat (State Q)) := by
  simp only [row,Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm]
  rw [Finset.sum_comm (f := fun i j => (y j * x i) • (act false j * act true i)),
      ← Finset.sum_add_distrib,dotProduct,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  simp_rw [mul_comm (y j),← smul_add,act_car (true,_) (false,j)]
  simp [TwistedVacuum.contraction,mul_comm]

theorem reversed (r : State Q) (K : Mat (State Q)) (x y : Q → ℂ) :
    (row false y * row true x * K) r r =
      (y ⬝ᵥ x) * K r r - y ⬝ᵥ rawPair r K *ᵥ x := by
  apply eq_sub_of_add_eq
  rw [← row_pair,add_comm,← Matrix.add_apply,← add_mul,row_car,smul_mul_assoc,one_mul,
    Matrix.smul_apply,smul_eq_mul]

end ColumnTwist

#print axioms ColumnTwist.row_pair
#print axioms ColumnTwist.row_car
#print axioms ColumnTwist.reversed
