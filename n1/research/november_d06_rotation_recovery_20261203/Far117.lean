import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

/-! Finite tensor moment routing and positive spectral test bookkeeping
   for D06 R117. The original transfer, Pin congruence, smooth limit and
   cubature proofs are analytic (far117.md), not formalized here. -/
namespace D06.R117Far
open scoped BigOperators

theorem exceptional_degree_two (a b c d : ℕ)
    (h1 : b+c+d ≤ 2) (h2 : a+c+d ≤ 2)
    (h3 : a+b+d ≤ 2) (h4 : a+b+c ≤ 2) :
    a+b+c+d ≤ 2 := by omega

theorem exceptional_degree_three (a b c d : ℕ)
    (h1 : b+c+d ≤ 3) (h2 : a+c+d ≤ 3)
    (h3 : a+b+d ≤ 3) (h4 : a+b+c ≤ 3) :
    a+b+c+d ≤ 3 ∨ (a=1 ∧ b=1 ∧ c=1 ∧ d=1) := by
  omega

theorem routing_large_transverse (r1 r2 r3 q1 q2 q3 : ℕ)
    (hr : 3 < r1+r2+r3) (hq : q1+q2+q3 ≤ 3) :
    r1 ≠ q1 ∨ r2 ≠ q2 ∨ r3 ≠ q3 := by omega

theorem moment_projector_dual
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (η p : κ → ι → ℝ) (f : ι → ℝ) (q r : κ)
    (hdual : ∀ a b, (∑ x : ι, p a x * η b x) = if a=b then 1 else 0) :
    (∑ x : ι, p q x * (η r x * (∑ y : ι, p r y * f y))) =
      if q=r then (∑ y : ι, p q y * f y) else 0 := by
  calc
    _ = (∑ x : ι, p q x * η r x) * (∑ y : ι, p r y * f y) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by
      rw [hdual]
      split_ifs with h
      · subst r
        simp
      · simp

theorem complement_moment_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (η p : κ → ι → ℝ) (f : ι → ℝ) (q : κ)
    (hdual : ∀ a b, (∑ x : ι, p a x * η b x) = if a=b then 1 else 0) :
    (∑ x : ι, p q x * (f x - ∑ r : κ, η r x * (∑ y : ι, p r y * f y))) = 0 := by
  let m : κ → ℝ := fun r => ∑ y : ι, p r y * f y
  have hm (r : κ) : (∑ x : ι, p q x * (η r x * m r)) =
      (if q=r then m q else 0) := by
    simpa [m] using moment_projector_dual η p f q r hdual
  have hs : (∑ x : ι, p q x * (∑ r : κ, η r x * m r)) = m q := by
    calc
      _ = ∑ r : κ, ∑ x : ι, p q x * (η r x * m r) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ r : κ, (if q=r then m q else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hm r
      _ = m q := by simp
  change (∑ x : ι, p q x * (f x - ∑ r : κ, η r x * m r)) = 0
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hs]
  change m q - m q = 0
  ring

theorem tensor_dual_routing (r1 r2 r3 q1 q2 q3 : ℕ)
    (u1 u2 u3 : ℝ)
    (h1 : u1 = if q1=r1 then 1 else 0)
    (h2 : u2 = if q2=r2 then 1 else 0)
    (h3 : u3 = if q3=r3 then 1 else 0)
    (hr : 3 < r1+r2+r3) (hq : q1+q2+q3 ≤ 3) :
    u1 * u2 * u3 = 0 := by
  rcases routing_large_transverse r1 r2 r3 q1 q2 q3 hr hq with h | h | h
  · rw [h1, ite_eq_right (Ne.symm h), zero_mul, zero_mul]
  · rw [h2, ite_eq_right (Ne.symm h), mul_zero, zero_mul]
  · rw [h3, ite_eq_right (Ne.symm h), mul_zero]

theorem zero_sector_arbitrary_clock
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → κ → ℝ) (s : ι → ℝ)
    (h : ∀ t, (∑ z : κ, w t z)=0) :
    (∑ t : ι, ∑ z : κ, w t z * s t) = 0 := by
  simp_rw [← Finset.sum_mul, h, zero_mul]
  simp

theorem soft_clock_product_bound
    {ι κ : Type*} (T : Finset ι) (S : Finset κ)
    (v ω : ι → κ → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hv : ∀ t ∈ T, ∀ k ∈ S, |v t k| ≤ A)
    (hw : ∀ t ∈ T, ∀ k ∈ S, 0 ≤ ω t k ∧ ω t k ≤ B) :
    (∑ t ∈ T, ∑ k ∈ S, |v t k| * ω t k) ≤
      (T.card : ℝ) * (S.card : ℝ) * A * B := by
  calc
    _ ≤ ∑ _t ∈ T, ∑ _k ∈ S, A*B := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul (hv t ht k hk) (hw t ht k hk).2 (hw t ht k hk).1 hA
    _ = _ := by
      simp
      ring

theorem fourth_order_shell_price
    (a b K N B : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hN : N ≠ 0) :
    (1/a^2)*(a*b)^4*b^3*(b*K)^4*b*(N*K)^3*(B/(b*N^3)) =
    B*a^2*b^11*K^7 := by
  field_simp

theorem cubic_fallback_shell_price
    (a b K N B : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hN : N ≠ 0) :
    (1/a^2)*(a*b)^4*b^3*(b*K)^3*b*(N*K)^3*(B/(b*N^3)) =
    B*a^2*b^10*K^6 := by
  field_simp

theorem periodic_derivative_sum_zero
    {ι : Type*} [Fintype ι] (shift : ι ≃ ι) (f : ι → ℝ) (γ : ℝ) :
    (∑ x : ι, γ*(f (shift x)-f (shift.symm x))/2) = 0 := by
  calc
    _ = ∑ x : ι, ((γ/2)*f (shift x) - (γ/2)*f (shift.symm x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (γ/2)* (∑ x : ι, f (shift x)) -
        (γ/2)* (∑ x : ι, f (shift.symm x)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 0 := by
      rw [Equiv.sum_comp shift f, Equiv.sum_comp shift.symm f]
      ring

#print axioms exceptional_degree_two
#print axioms exceptional_degree_three
#print axioms routing_large_transverse
#print axioms moment_projector_dual
#print axioms complement_moment_zero
#print axioms tensor_dual_routing
#print axioms zero_sector_arbitrary_clock
#print axioms soft_clock_product_bound
#print axioms fourth_order_shell_price
#print axioms cubic_fallback_shell_price
#print axioms periodic_derivative_sum_zero
end D06.R117Far
