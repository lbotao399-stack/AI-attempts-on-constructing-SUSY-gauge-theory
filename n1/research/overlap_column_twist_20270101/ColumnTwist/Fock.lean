import ColumnTwist.Occupation

/-! Conjugation by the occupation phases on the original bit Fock space. The phase of the reference bra cancels in conjugation. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def turn : Mat (State Q) →ₐ[ℂ] Mat (State Q) where
  toFun M r s := phase r * M r s * conj (phase s)
  map_zero' := by ext; simp
  map_add' M N := by ext; simp [mul_add,add_mul]
  map_one' := by
    ext r s
    rw [Matrix.one_apply]
    by_cases e : r = s
    · subst s; simp [phase_unit]
    · simp [e]
  map_mul' M N := by
    ext r s
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (phase j * conj (phase j)) * (phase r * (M r j * N j s) * conj (phase s)) := by
        rw [phase_unit,one_mul]
      _ = _ := by ring
  commutes' z := by
    ext r s
    rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    by_cases e : r = s
    · subst s
      simp only [if_true,mul_one]
      rw [mul_right_comm,phase_unit,one_mul]
    · simp [e]

theorem at_state (M : Mat (State Q)) (r s : State Q) :
    turn M r s = phase r * M r s * conj (phase s) := rfl

theorem fixed_read (M : Mat (State Q)) (r : State Q) : turn M r r = M r r := by
  rw [at_state,mul_right_comm,phase_unit,one_mul]

theorem turn_act (b : Bool) (i : Q) : turn (act b i) = sign b • act b i := by
  ext r s
  rw [at_state,Matrix.smul_apply,smul_eq_mul,act]
  split
  · next e =>
      split
      · next m =>
        subst s
        rw [changed i r,e,mul_right_comm _ (stringSign i r),
          mul_assoc (sign b) _ (conj (phase (toggle i r))),phase_unit,mul_one]
      · ring
  · ring

end ColumnTwist

#print axioms ColumnTwist.at_state
#print axioms ColumnTwist.fixed_read
#print axioms ColumnTwist.turn_act
