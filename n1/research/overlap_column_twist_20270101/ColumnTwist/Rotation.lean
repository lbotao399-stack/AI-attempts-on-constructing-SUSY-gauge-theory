import ColumnTwist.FermionRow

/-! The complete one-body exponential is invariant. Even mass pairs instead acquire the sign minus one, including the source at the right end. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem turn_exp (X : Mat (State Q)) : turn (exponential X) = exponential (turn X) := by
  exact NormedSpace.map_exp ℝ turn turn.toLinearMap.continuous_of_finiteDimensional X

theorem rotation (r : State Q) (M : Mat Q) (u : ℝ) :
    turn (exponential (u • quantize (bitFermions r) M)) =
      exponential (u • quantize (bitFermions r) M) := by
  rw [turn_exp,← Complex.coe_smul,map_smul,diagonal_body]

open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ} (r : State (Slot n))

theorem mass_sign : turn (insertion (bitFermions r)) = -insertion (bitFermions r) := by
  simp only [insertion,massPair,map_sum,map_sub,map_mul,bitFermions,turn_act,
    smul_mul_smul_comm]
  simp [sign,Complex.I_mul_I,neg_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  abel

theorem source_sign : turn (initial (bitFermions r)) = -initial (bitFermions r) := by
  simp only [initial,createPair,map_sum,map_sub,map_mul,bitFermions,turn_act,
    smul_mul_smul_comm]
  simp [sign,Complex.I_mul_I,neg_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  abel

theorem heat_turn (H : Op n) (u m : ℝ) :
    turn (heat (bitFermions r) H u m) =
      exponential ((-m) • insertion (bitFermions r)) *
      exponential (u • quantize (bitFermions r) H) * exponential (-initial (bitFermions r)) := by
  rw [heat,map_mul,map_mul,rotation,turn_exp,turn_exp,source_sign,← Complex.coe_smul,
    map_smul,mass_sign,Complex.coe_smul,smul_neg,neg_smul]

end ColumnTwist

#print axioms ColumnTwist.turn_exp
#print axioms ColumnTwist.rotation
#print axioms ColumnTwist.mass_sign
#print axioms ColumnTwist.source_sign
#print axioms ColumnTwist.heat_turn
