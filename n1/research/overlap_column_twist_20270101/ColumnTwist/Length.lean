import ColumnTwist.Power

/-! The relative particle number is read modulo four including on non-vacuum rank sectors. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q]

def number (r : State Q) := ∑ i, if r i then 1 else 0

theorem phase_number (r : State Q) : phase r = Complex.I ^ number r := by
  rw [number,phase,Finset.prod_congr rfl
    (g := fun i => Complex.I ^ (if r i then 1 else 0 : ℕ)) (by
      intro i _
      cases h : r i <;> simp [bit,h]),Finset.prod_pow_eq_pow_sum]

theorem four_I : Complex.I ^ (4:ℤ) = 1 := by
  change Complex.I ^ (4:ℕ) = 1
  rw [show (4:ℕ) = 2 * 2 by decide,pow_mul,Complex.I_sq]
  norm_num

theorem same_phase {a b : ℕ} (d : (4:ℤ) ∣ (a:ℤ) - (b:ℤ)) :
    Complex.I ^ a = Complex.I ^ b := by
  obtain ⟨k,h⟩ := d
  have e : Complex.I ^ ((a:ℤ)-(b:ℤ)) = 1 := by
    rw [h,zpow_mul,four_I,one_zpow]
  rw [zpow_sub₀ Complex.I_ne_zero,zpow_natCast,zpow_natCast] at e
  exact (div_eq_one_iff_eq (pow_ne_zero _ Complex.I_ne_zero)).mp e

theorem same_number (r s : State Q)
    (d : (4:ℤ) ∣ (number r:ℤ) - (number s:ℤ)) : phase r = phase s := by
  rw [phase_number,phase_number,same_phase d]

end ColumnTwist

#print axioms ColumnTwist.phase_number
#print axioms ColumnTwist.four_I
#print axioms ColumnTwist.same_phase
#print axioms ColumnTwist.same_number
