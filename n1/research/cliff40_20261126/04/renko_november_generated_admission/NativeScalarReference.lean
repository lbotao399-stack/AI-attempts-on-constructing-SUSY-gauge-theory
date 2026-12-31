import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace NativeScalarReference

theorem small_penalty_budget (p K : ℝ) (hK : 0 < K)
    (hp : p ≤ 1/(56*K)) :
    4*p*K+24*p*K ≤ 1/2 := by
  have hh := (le_div_iff₀ (by positivity : 0 < 56*K)).1 hp
  linarith

theorem coefficient_sum_bound (Bp Bc : ℝ) (hp : 0 ≤ Bp)
    (hc : 0 ≤ Bc) (h : Bp+Bc ≤ 1/2) :
    (Bc+(2/3)*Bp)/(3-Bp) ≤ 1/6 := by
  have hd : 0 < 3-Bp := by linarith
  apply (div_le_iff₀ hd).2
  linarith

theorem coefficient_l1_bound (Bp Bc : ℝ) (_hp : 0 ≤ Bp)
    (hc : 0 ≤ Bc) (h : Bp+Bc ≤ 1/2) :
    (6+Bc)/(3-Bp) ≤ 12/5 := by
  have hd : 0 < 3-Bp := by linarith
  apply (div_le_iff₀ hd).2
  linarith

theorem ward_pair_lower (s ec e : ℝ) (hs : s ≤ 7/8)
    (hec : ec ≤ 1/96) (he : -(1/32) ≤ e) :
    1/12 ≤ |-(1-ec)+s-e| := by
  have hh : 1/12 ≤ -(-(1-ec)+s-e) := by linarith
  exact hh.trans (neg_le_abs _)

theorem residual_fisher_floor (t K F V a : ℝ)
    (ht : 0 < t) (hK : 0 < K) (hF : 0 ≤ F)
    (ha : 1/12 ≤ a) (hCS : a^2 ≤ V*F)
    (hv : V ≤ K/t) :
    t/(144*K) ≤ F := by
  have ha0 : 0 ≤ a := by linarith
  have hh := mul_le_mul ha ha (by norm_num : (0:ℝ) ≤ 1/12) ha0
  have h1 : 1/144 ≤ a^2 := by nlinarith only [hh]
  have h2 : 1/144 ≤ (K/t)*F :=
    h1.trans (hCS.trans (mul_le_mul_of_nonneg_right hv hF))
  have h3 : (1/144)*t ≤ K*F := by
    apply (le_div_iff₀ ht).1
    simpa only [div_mul_eq_mul_div] using h2
  apply (div_le_iff₀ (by positivity : 0 < 144*K)).2
  linarith

theorem scalar_projection_identity (F h g k : ℝ) (hg : g ≠ 0) :
    F-2*k*h+k^2*g = F-h^2/g+g*(k-h/g)^2 := by
  field_simp; ring

theorem weighted_compatibility {ι : Type*} (I : Finset ι)
    (g a : ι → ℝ) (k m : ℝ)
    (hm : (∑ i ∈ I, g i*(a i-m)) = 0) :
    (∑ i ∈ I, g i*(k-a i)^2) =
      (∑ i ∈ I, g i*(a i-m)^2) + (∑ i ∈ I, g i)*(k-m)^2 := by
  calc
    _ = ∑ i ∈ I, (g i*(a i-m)^2 + g i*(k-m)^2 -
        (2*(k-m))*(g i*(a i-m))) := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hm]
      ring

theorem finite_projected_test {ι : Type*} (I : Finset ι)
    (k P : ι → ℝ) (s : ℝ)
    (h : ∀ i ∈ I, P i = 0) :
    s + (∑ i ∈ I, k i*P i) = s := by
  rw [Finset.sum_eq_zero (fun i hi => by rw [h i hi, mul_zero]), add_zero]

#print axioms weighted_compatibility
#print axioms finite_projected_test
#print axioms small_penalty_budget
#print axioms coefficient_sum_bound
#print axioms coefficient_l1_bound
#print axioms ward_pair_lower
#print axioms residual_fisher_floor
#print axioms scalar_projection_identity
end NativeScalarReference
