import TwistedVacuum.Creation

/-! The explicit finite Fock matrices satisfy the filled-state laws for any occupation. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem bit_letter (r : State Q) (p : Bool) (i : Q) :
    letter (bitFermions r) (p,i) = act p i := by cases p <;> rfl

theorem act_car (u v : Letter Q) : act u.1 u.2 * act v.1 v.2 +
    act v.1 v.2 * act u.1 u.2 = contraction u v • (1 : Mat (State Q)) := by
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,j⟩
  by_cases h : i = j
  · subst j
    by_cases e : p = q <;> simp [act_same,contraction,e]
  · simp only [act_other p q h,contraction,h,and_false,ite_false,zero_smul]

theorem act_left (r : State Q) {p : Bool} {i : Q} (h : p ≠ r i) (s : State Q) :
    act p i r s = 0 := by simp [act,h.symm]

theorem act_right (r : State Q) {p : Bool} {i : Q} (h : p = r i) (s : State Q) :
    act p i s r = 0 := by
  apply star_eq_zero.mp
  change (act p i)ᴴ r s = 0
  rw [act_star]
  apply act_left
  simp [h]

theorem bit_filled (r : State Q) : Filled (bitFermions r) r := by
  constructor
  · exact Matrix.one_apply_eq r
  · rintro ⟨p,i⟩ ⟨q,j⟩
    rw [bit_letter,bit_letter]
    exact act_car (p,i) (q,j)
  · rintro ⟨p,i⟩ h M
    rw [bit_letter]
    change (act p i * M) r r = _
    simp [Matrix.mul_apply,act_left r (show p ≠ r i from h)]
  · rintro ⟨p,i⟩ h M
    rw [bit_letter]
    change (M * act p i) r r = _
    simp [Matrix.mul_apply,act_right r (show p = r i from h)]

#print axioms TwistedVacuum.bit_letter
#print axioms TwistedVacuum.act_car
#print axioms TwistedVacuum.act_left
#print axioms TwistedVacuum.act_right
#print axioms TwistedVacuum.bit_filled

end TwistedVacuum
end
