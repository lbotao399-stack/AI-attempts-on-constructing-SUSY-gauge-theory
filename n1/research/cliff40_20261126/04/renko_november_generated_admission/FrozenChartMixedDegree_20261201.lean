import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace FrozenChartMixedDegree

theorem centered_second {A : Type*} [CommRing A] (m1 m2 c : A) :
    (m2 + 2*c*m1 + c^2) - (m1+c)^2 = m2-m1^2 := by ring

theorem three_matchings {A : Type*} [CommRing A]
    (ab cd ac bd ad bc abcd acbd adbc : A) :
    (abcd-acbd+adbc)-(ab*cd-ac*bd+ad*bc) =
      (abcd-ab*cd)-(acbd-ac*bd)+(adbc-ad*bc) := by ring

theorem weighted_source_price (s r1 r2 e : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (_hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (he : 0 ≤ e) :
    e*(s*r1+s^2*r2) ≤ e*s*(r1+r2) := by
  have h : s^2 ≤ s := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)]
  have hh := mul_le_mul_of_nonneg_right h hr2
  nlinarith [mul_le_mul_of_nonneg_left hh he]

theorem one_grade_extract (R A C : ℝ) (k n : ℕ)
    (hR : 1 ≤ R) (hkn : k ≤ n) (hA : 0 ≤ A) (h : R^n*A ≤ C) :
    R^k*A ≤ C :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hkn) hA).trans h

theorem two_grade_extract (R s A C : ℝ) (n m : ℕ)
    (hR : 1 ≤ R) (hs : 0 ≤ s) (hA : 0 ≤ A) (h : R^n*s^m*A ≤ C) :
    s^m*A ≤ C := by
  have hp : 1 ≤ R^n := one_le_pow₀ hR
  have hz : 0 ≤ s^m*A := mul_nonneg (pow_nonneg hs _) hA
  calc
    s^m*A = 1*(s^m*A) := (one_mul _).symm
    _ ≤ R^n*(s^m*A) := mul_le_mul_of_nonneg_right hp hz
    _ = R^n*s^m*A := by ring
    _ ≤ C := h

theorem finite_retained_tail {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (a : ι → ℝ) (R C : ℝ) (k : ℕ)
    (hR : 1 ≤ R) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hk : ∀ i ∈ I, k ≤ d i)
    (h : (∑ i ∈ I, R^(d i)*a i) ≤ C) :
    R^k*(∑ i ∈ I, a i) ≤ C := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (hk i hi)) (ha i hi)).trans h

theorem half_series_finite (n : ℕ) :
    (∑ k ∈ Finset.range n, (1/2 : ℝ)^k) ≤ 2 := by
  have heq : (∑ k ∈ Finset.range n, (1/2 : ℝ)^k) = 2*(1-(1/2 : ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [heq]
  nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

#print axioms centered_second
#print axioms three_matchings
#print axioms weighted_source_price
#print axioms one_grade_extract
#print axioms two_grade_extract
#print axioms finite_retained_tail
#print axioms half_series_finite
end FrozenChartMixedDegree
