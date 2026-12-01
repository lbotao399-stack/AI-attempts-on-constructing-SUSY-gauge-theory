import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace CenterSensitiveGeneratedOperator

theorem site_square (a b : ℝ) :
    (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]

theorem bond_square (a b c : ℝ) :
    (a+b+c)^2 ≤ 3*a^2+3*b^2+3*c^2 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

theorem schur_budget (a A E : ℝ) (ha : 1 ≤ a) (hA : 0 ≤ A) :
    48*A+(3+192*a)*E ≤ (6+384*a)*(A+E/2) := by
  have h := mul_nonneg (sub_nonneg.mpr ha) hA
  nlinarith

theorem center_lower (q : ℝ) (h : |q| ≤ 1) :
    16*(2*(1-|q|)) ≤ 32*(1-q^2) := by
  by_cases hq : 0 ≤ q
  · rw [abs_of_nonneg hq] at h ⊢
    nlinarith [mul_nonneg hq (sub_nonneg.mpr h)]
  · have hq' : q ≤ 0 := le_of_not_ge hq
    rw [abs_of_nonpos hq'] at h ⊢
    nlinarith [mul_nonneg (neg_nonneg.mpr hq') (show 0 ≤ 1+q by linarith)]

theorem energy_extract (S K N δ d phase : ℝ) (hK : 0 < K)
    (h1 : 8*δ^2*d*N ≤ K*S+phase) (h2 : phase ≤ 4*δ^2*d*N) :
    4*δ^2*d*N/K ≤ S := by
  apply (div_le_iff₀ hK).2
  linarith

theorem twelve_test_bound (x : Fin 12 → ℝ) (s c : ℝ)
    (h : ∀ a, x a ≤ s) (hgap : c/2 ≤ ∑ a, x a) :
    c/24 ≤ s := by
  have hs : (∑ a, x a) ≤ ∑ _a : Fin 12, s :=
    Finset.sum_le_sum fun a _ => h a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  linarith

#print axioms site_square
#print axioms bond_square
#print axioms schur_budget
#print axioms center_lower
#print axioms energy_extract
#print axioms twelve_test_bound
end CenterSensitiveGeneratedOperator
