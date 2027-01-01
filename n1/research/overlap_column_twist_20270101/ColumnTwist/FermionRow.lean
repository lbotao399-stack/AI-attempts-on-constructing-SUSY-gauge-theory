import ColumnTwist.Power
import TwistedVacuum.Ket

/-! A linear combination in either type may use every component of its argument. The identity also applies after arbitrary matrices in the argument and to the original one-body exponential generator. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def row (b : Bool) (x : Q → ℂ) : Mat (State Q) :=
  ∑ i, x i • act b i

theorem turn_row (b : Bool) (x : Q → ℂ) : turn (row b x) = sign b • row b x := by
  rw [row,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,turn_act,smul_comm]

theorem turn_row_star (b : Bool) (x : Q → ℂ) :
    turn (row b x)ᴴ = sign (!b) • (row b x)ᴴ := by
  rw [turn_star,turn_row,Matrix.conjTranspose_smul,← inverse_bit]
  rfl

theorem diagonal_body (r : State Q) (M : Mat Q) :
    turn (quantize (bitFermions r) M) = quantize (bitFermions r) M := by
  simp only [quantize,map_sum,map_smul,map_mul,bitFermions,turn_act,smul_mul_smul_comm]
  simp [sign,Complex.I_mul_I]

theorem act_ne (b : Bool) (i : Q) : act b i ≠ 0 := by
  have h := act_same b (!b) i
  intro e
  rw [e,zero_mul,mul_zero,add_zero,if_pos (by cases b <;> decide)] at h
  exact zero_ne_one h

end ColumnTwist

#print axioms ColumnTwist.turn_row
#print axioms ColumnTwist.turn_row_star
#print axioms ColumnTwist.diagonal_body
#print axioms ColumnTwist.act_ne
