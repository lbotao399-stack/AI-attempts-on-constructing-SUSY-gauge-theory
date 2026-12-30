import TwistedVacuum.PairAlgebra

/-! The minus in the hole product gives a positive refill on the occupied sites. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem refill_mode (r : State Q) (i : Q) (hi : r i = true) (T : Mat (State Q)) :
    (bitFermions r).vacuum (T * (act true i * act false i)) = (bitFermions r).vacuum T := by
  have h : (bitFermions r).vacuum (T * act false i * act true i) = 0 :=
    (bit_filled r).right (true,i) hi.symm (T * act false i)
  have he := act_same true false i
  rw [if_pos (by decide)] at he
  apply eq_of_sub_eq_zero
  rw [eq_sub_of_add_eq he,mul_sub,mul_one,map_sub,← mul_assoc,h]
  simp

theorem refill_pair (r : State Q) {i j : Q} (hd : i ≠ j)
    (hi : r i = true) (hj : r j = true) (T : Mat (State Q)) :
    (bitFermions r).vacuum (T * (twoActs true i j * -twoActs false i j)) =
      (bitFermions r).vacuum T := by
  have he : twoActs true i j * -twoActs false i j =
      (act true i * act false i) * (act true j * act false j) := by
    unfold twoActs
    rw [mul_neg,← mul_assoc,mul_assoc _ (act true j),anti true false j i (.inr hd.symm),
      mul_neg,neg_mul,neg_neg,← mul_assoc,mul_assoc _ (act true j)]
  rw [he,← mul_assoc,refill_mode r j hj,refill_mode r i hi]

theorem empty_pair (p : Bool) (i j k : Q) (hk : k = i ∨ k = j) :
    act p k * twoActs p i j = 0 := by
  unfold twoActs
  rcases hk with (rfl|rfl)
  · rw [← mul_assoc,square_zero,zero_mul]
  · rw [← mul_assoc,anti p p _ _ (.inl rfl),neg_mul,mul_assoc,square_zero,mul_zero,neg_zero]

#print axioms TwistedVacuum.refill_mode
#print axioms TwistedVacuum.refill_pair
#print axioms TwistedVacuum.empty_pair

end TwistedVacuum
end
