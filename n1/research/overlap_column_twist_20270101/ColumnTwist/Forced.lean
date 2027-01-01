import ColumnTwist.Oblique

/-! Exact entries forced by the filled bra before doing any expansion. The unspecified off-diagonal block records replacements of occupied columns by vacant ones. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (r : State Q) (K : Mat (State Q)) (i j : Q)

theorem vacant_col (h : r i = false) : rawPair r K j i = 0 := by
  unfold rawPair
  rw [mul_assoc]
  exact (bit_filled r).left (true,i) (by simp [h]) _

theorem filled_row (h : r j = true) :
    rawPair r K j i = if j = i then K r r else 0 := by
  have a := act_car (true,i) (false,j)
  have e : (act false j * act true i * K) r r = 0 := by
    rw [mul_assoc]
    exact (bit_filled r).left (false,j) (by simp [h]) _
  unfold rawPair
  rw [← add_zero ((act true i * act false j * K) r r),← e,← Matrix.add_apply,← add_mul]
  simp only at a
  rw [a,smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]
  simp [TwistedVacuum.contraction,eq_comm,e]

theorem vacant_bare (h : r j = false) :
    rawPair r 1 j i = 0 := by
  unfold rawPair
  rw [mul_one]
  exact (bit_filled r).right (false,j) h.symm _

theorem no_replace :
    rawPair r 1 j i = if j = i ∧ r i = true then 1 else 0 := by
  cases e : r j with
  | false =>
    rw [vacant_bare r i j e,if_neg]
    rintro ⟨rfl,t⟩
    simp [e] at t
  | true =>
    rw [filled_row r 1 i j e]
    by_cases t : j = i
    · subst i; simp [e]
    · simp [t]

end ColumnTwist

#print axioms ColumnTwist.vacant_col
#print axioms ColumnTwist.filled_row
#print axioms ColumnTwist.vacant_bare
#print axioms ColumnTwist.no_replace
