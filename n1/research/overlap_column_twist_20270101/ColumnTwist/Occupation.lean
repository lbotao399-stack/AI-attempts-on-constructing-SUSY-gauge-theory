import TwistedVacuum.Creation

/-! The quarter action on the finite Fock matrices. A mode contributes one power of i precisely when it is occupied. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q]

def bit (b : Bool) : ℂ := if b then Complex.I else 1
def sign (b : Bool) : ℂ := if b then Complex.I else -Complex.I

def phase (r : State Q) : ℂ := ∏ i, bit (r i)

theorem phase_unit (r : State Q) : phase r * conj (phase r) = 1 := by
  unfold phase
  rw [map_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases r i <;> simp [bit,Complex.I_mul_I]

theorem phase_four (r : State Q) : phase r ^ 4 = 1 := by
  unfold phase
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  cases r i <;> simp [bit,show (4:ℕ) = 2 * 2 by decide,pow_mul,Complex.I_sq]

theorem changed [DecidableEq Q] (i : Q) (r : State Q) :
    phase r = sign (r i) * phase (toggle i r) := by
  classical
  unfold phase
  rw [← Finset.mul_prod_erase _ (fun j => bit (r j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => bit (toggle i r j)) (Finset.mem_univ i),
    ← mul_assoc,toggle_same]
  congr 1
  · cases r i <;> simp [bit,sign,Complex.I_mul_I]
  apply Finset.prod_congr rfl
  intro j hj
  rw [toggle_other (Finset.mem_erase.mp hj).1]

theorem inverse_bit (b : Bool) : conj (sign b) = sign (!b) := by
  cases b <;> simp [sign]

end ColumnTwist

#print axioms ColumnTwist.phase_unit
#print axioms ColumnTwist.phase_four
#print axioms ColumnTwist.changed
#print axioms ColumnTwist.inverse_bit
