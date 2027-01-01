import ColumnTwist.Forced

/-! Evaluation of one replacement in the actual CAR matrices with an arbitrary suffix. Its sign is positive in the creation-removal order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (r : State Q) (a b : Q) (K : Mat (State Q))

theorem exchange (i j : Q) :
    rawPair r (act true a * act false b * K) j i =
      (if j = a then rawPair r K b i else 0) -
      (act true i * act true a * (act false j * (act false b * K))) r r := by
  have h := act_car (false,j) (true,a)
  simp only [TwistedVacuum.contraction,ne_eq,Bool.false_eq_true,not_false_eq_true,true_and] at h
  unfold rawPair
  rw [mul_assoc (act true a),mul_assoc,← mul_assoc (act false j),eq_sub_of_add_eq h,
    sub_mul,mul_sub,Matrix.sub_apply,smul_mul_assoc,one_mul,mul_smul_comm,Matrix.smul_apply,
    smul_eq_mul]
  simp [mul_assoc]

theorem hit (ha : r a = false) (hb : r b = true) (i j : Q) :
    rawPair r (act true a * act false b * K) j i =
      if j = a ∧ i = b then K r r else 0 := by
  have h := act_car (true,i) (true,a)
  simp only [TwistedVacuum.contraction,ne_eq,not_true_eq_false,false_and,ite_false,zero_smul] at h
  have e : act true i * act true a = -(act true a * act true i) := (neg_eq_of_add_eq_zero_left h).symm
  have z (X : Mat (State Q)) : (act true a * X) r r = 0 :=
    (bit_filled r).left (true,a) (by simp [ha]) X
  rw [exchange,e,neg_mul,Matrix.neg_apply,mul_assoc (act true a),z,neg_zero,sub_zero,
    filled_row r K i b hb]
  by_cases u : j = a <;> simp [u,eq_comm]

end ColumnTwist

#print axioms ColumnTwist.exchange
#print axioms ColumnTwist.hit
