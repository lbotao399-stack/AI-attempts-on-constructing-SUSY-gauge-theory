import TwistedVacuum.Orientation

/-! Removal and refill for the negative chirality pair. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem vacant_mode (r : State Q) (i : Q) (hi : r i = false) (T : Mat (State Q)) :
    (bitFermions r).vacuum (T * (act false i * act true i)) = (bitFermions r).vacuum T := by
  have h : (bitFermions r).vacuum (T * act true i * act false i) = 0 :=
    (bit_filled r).right (false,i) hi.symm (T * act true i)
  have he := act_same false true i
  rw [if_pos (by decide)] at he
  rw [eq_sub_of_add_eq he,mul_sub,mul_one,map_sub,← mul_assoc,h,sub_zero]

theorem vacant_pair (r : State Q) {i j : Q} (hd : i ≠ j)
    (hi : r i = false) (hj : r j = false) (T : Mat (State Q)) :
    (bitFermions r).vacuum (T * (-twoActs false i j * twoActs true i j)) =
      (bitFermions r).vacuum T := by
  rw [neg_mul,← mul_neg]
  have he : twoActs false i j * -twoActs true i j =
      (act false i * act true i) * (act false j * act true j) := by
    unfold twoActs
    rw [mul_neg,← mul_assoc,mul_assoc _ (act false j),anti false true j i (.inr hd.symm),
      mul_neg,neg_mul,neg_neg,← mul_assoc,mul_assoc _ (act false j)]
  rw [he,← mul_assoc,vacant_mode r j hj,vacant_mode r i hi]

#print axioms TwistedVacuum.vacant_mode
#print axioms TwistedVacuum.vacant_pair

end TwistedVacuum
end
