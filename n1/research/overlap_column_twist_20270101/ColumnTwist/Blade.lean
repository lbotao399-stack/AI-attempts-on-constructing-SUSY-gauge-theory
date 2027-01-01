import ColumnTwist.FermionRow

/-! A column in the original bit space with reference bra fixed. This construction does not assume a nonzero overlap. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]
def seed (r : State Q) : Mat (State Q) :=
  fun v u => if v = (fun _ => false) ∧ u = r then 1 else 0

def blade (r : State Q) (l : List (Q → ℂ)) :=
  (l.map (row true)).prod * seed r

theorem seed_character (r : State Q) : turn (seed r) = conj (phase r) • seed r := by
  ext v u
  rw [at_state,Matrix.smul_apply,smul_eq_mul,seed]
  by_cases e : v = (fun _ => false) ∧ u = r
  · rcases e with ⟨rfl,rfl⟩
    simp [phase,bit]
  · simp [e]

theorem vacuum_column (r : State Q) (M : Mat (State Q)) (v : State Q) :
    (M * seed r) v r = M v (fun _ => false) := by
  simp [Matrix.mul_apply,seed]

theorem blade_character (r : State Q) (l : List (Q → ℂ)) :
    turn (blade r l) = (Complex.I ^ l.length * conj (phase r)) • blade r l := by
  induction l with
  | nil => simpa [blade] using seed_character r
  | cons a l ih =>
    rw [show blade r (a::l) = row true a * blade r l by simp [blade,mul_assoc],
      map_mul,turn_row,ih,smul_mul_smul_comm,List.length_cons,pow_succ',mul_assoc]
    rfl

end ColumnTwist

#print axioms ColumnTwist.seed_character
#print axioms ColumnTwist.vacuum_column
#print axioms ColumnTwist.blade_character
