import Source

/-! Evaluate the actual mass dependence as a finite polynomial in m and
1−m. Each weight is an undivided raw insertion coefficient of the supplier. -/
set_option autoImplicit false
noncomputable section
open Finset Majorana1655
namespace Actual1655
variable {d : ℕ}

theorem monomial (m : ℂ) (j : ℕ) : powers m j = m^j := by
  induction j with
  | zero => simp [powers]
  | succ k ih => rw [powers,ih,pow_succ]

theorem weight_formula (m : ℂ) (k j : ℕ) :
    diffs k (powers m) j = m^j * (1-m)^k := by
  induction k generalizing j with
  | zero => simp [diffs,monomial]
  | succ k ih =>
    rw [diffs_succ,delta,ih,ih,pow_succ,pow_succ]
    ring

theorem saturation_linear (p : Expansion ℂ d) (r : ℕ) (f : ℕ → ℕ → ℂ) (g : ℕ → ℂ) :
    saturation p (fun i => ∑ j ∈ range r, f j i * g j) =
      ∑ j ∈ range r, saturation p (f j) * g j := by
  induction p generalizing f with
  | leaf w => simp only [saturation,Finset.mul_sum,mul_assoc]
  | plus l t il it =>
    simp only [saturation,il,it,add_mul,Finset.sum_add_distrib]
  | edge a c p ih =>
    have hk := ih (fun j => up (f j))
    rw [saturation,ih]
    have shift : up (fun i => ∑ j ∈ range r, f j i * g j) =
        fun i => ∑ j ∈ range r, up (f j) i * g j := rfl
    rw [shift,hk]
    simp only [saturation,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]

theorem saturation_finite (p : Expansion ℂ d) (g : ℕ → ℂ) :
    saturation p g = ∑ j ∈ range (d+1), saturation p (unitAt j) * g j := by
  rw [← saturation_linear p (d+1) unitAt g]
  apply sat_bound
  intro i hi
  simp [unitAt,ite_mul,show i < d+1 by omega]

def rawPolynomial (p : Expansion ℂ d) (m : ℂ) : ℂ :=
  ∑ j ∈ range (d+1), saturation p (unitAt j) * (m^j * (1-m)^(d-j))

theorem asPolynomial (p : Expansion ℂ d) (m : ℂ) :
    saturation p (fun j => diffs (d-j) (powers m) j) = rawPolynomial p m := by
  rw [saturation_finite]
  simp only [weight_formula,rawPolynomial]

theorem polynomial_zero (p : Expansion ℂ d) :
    rawPolynomial p 0 = saturation p (unitAt 0) := by
  rw [rawPolynomial,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro j _ hj
    simp [zero_pow hj]

theorem polynomial_one (p : Expansion ℂ d) :
    rawPolynomial p 1 = saturation p (unitAt d) := by
  rw [rawPolynomial,Finset.sum_eq_single_of_mem d (by simp)]
  · simp
  · intro j hj ne
    have h := Finset.mem_range.mp hj
    simp [zero_pow (by omega : d-j ≠ 0)]

theorem coefficient_one (p : Expansion ℂ d) :
    mass p (unitAt 1) = saturation p (unitAt 1) - d * rawPolynomial p 0 := by
  have c (n : ℕ) (z : ℂ) : copies n z = n * z := by
    induction n with
    | zero => simp [copies]
    | succ n ih => rw [copies,ih,Nat.cast_succ]; ring
  rw [polynomial_zero,eq_sub_iff_add_eq,← c,← zero_test complexLaws.toLaws]
  exact first_test complexLaws.toLaws p

#print axioms monomial
#print axioms weight_formula
#print axioms saturation_linear
#print axioms saturation_finite
#print axioms asPolynomial
#print axioms polynomial_zero
#print axioms polynomial_one
#print axioms coefficient_one
end Actual1655
