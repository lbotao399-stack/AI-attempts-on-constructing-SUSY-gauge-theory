import SeaDisk.Mobius

/-! Any later additive mass coefficient dominates an earlier physical coefficient, with the full binomial multiplicity. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open scoped ComplexOrder
open Finset

theorem lift_contribution (P : ℂ[X]) (h : j ≤ k) (d : ℕ) :
    (C (P.coeff j)*X^j*(1+X)^(d-j)).coeff k =
      P.coeff j * (((d-j).choose (k-j):ℕ):ℂ) := by
  rw [mul_assoc,coeff_C_mul]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,add_comm j l,coeff_X_pow_mul,coeff_one_add_X_pow]

theorem lift_weighted (p : Bright P) (h : j ≤ k) (u : k ≤ d) :
    P.coeff j * (((d-j).choose (k-j):ℕ):ℂ) ≤ (fugacityLift d P).coeff k := by
  rw [fugacityLift,finset_sum_coeff,← lift_contribution P h]
  apply single_le_sum _ (mem_range.mpr (Nat.lt_succ_of_le (h.trans u)))
  have a : Bright 1 := by simpa using (bright_C (show (0:ℂ) ≤ 1 from zero_le_one))
  exact fun i _ => (((bright_C (p i)).mul (bright_X.pow i)).mul
    ((a.add bright_X).pow (d-i))) k

theorem lift_dominates (p : Bright P) (h : j ≤ k) (u : k ≤ d) :
    ‖P.coeff j‖ ≤ ‖(fugacityLift d P).coeff k‖ := by
  have g : 1 ≤ (((d-j).choose (k-j):ℕ):ℂ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right u j)
  have e := (le_mul_of_one_le_right (p j) g).trans (lift_weighted p h u)
  rw [axis_norm (p j),axis_norm (p.lift d k)] at e
  exact_mod_cast e

#print axioms SeaDisk.lift_contribution
#print axioms SeaDisk.lift_weighted
#print axioms SeaDisk.lift_dominates

end SeaDisk
end
