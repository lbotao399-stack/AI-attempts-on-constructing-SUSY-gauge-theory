import SeaDisk.Mirror

/-! Lowest nonzero Taylor degree is additive. Multiplication here is in the domain of complex polynomials. -/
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

theorem lowest_power (h : P ≠ 0) (k : ℕ) :
    (P^k).natTrailingDegree = k * P.natTrailingDegree := by
  induction k with
  | zero => rw [pow_zero,zero_mul,natTrailingDegree_one]
  | succ k ih =>
    rw [pow_succ,natTrailingDegree_mul (pow_ne_zero k h) h,ih,Nat.succ_mul]

theorem lowest_prod {ι : Type} (s : Finset ι) (F : ι → ℂ[X]) (h : ∀ i, F i ≠ 0) :
    (∏ i ∈ s, F i).natTrailingDegree = ∑ i ∈ s, (F i).natTrailingDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,natTrailingDegree_one]
  | @insert i s t ih =>
    rw [Finset.prod_insert t,Finset.sum_insert t,natTrailingDegree_mul (h i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => h j),ih]

theorem flip_coeff (P : ℂ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = P.coeff k * (-1:ℂ)^k := by
  induction P using Polynomial.induction_on' with
  | add A B a b => rw [add_comp,coeff_add,a,b,coeff_add,add_mul]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,neg_pow,
      ← mul_assoc,← map_one (C : ℂ →+* ℂ[X]),← map_neg,← map_pow,← map_mul,
      coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst j; rfl
    · simp

#print axioms SeaDisk.lowest_power
#print axioms SeaDisk.lowest_prod
#print axioms SeaDisk.flip_coeff

end SeaDisk
end
