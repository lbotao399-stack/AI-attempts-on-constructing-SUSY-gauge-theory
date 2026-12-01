import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace AllVOrbitQuadraticGap

/-- Diagonal energy control (the path proof supplies the bound on x). -/
theorem diagonal_floor (a b x c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ a + c*b) :
    x^2 ≤ (1+c^2)*(a^2+b^2) := by
  have hm : 0 ≤ a+c*b := add_nonneg ha (mul_nonneg hc hb)
  have hh : x^2 ≤ (a+c*b)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hm)]
  nlinarith [sq_nonneg (c*a-b)]

/-- Exact Schur completion in scalar real inner-product variables. -/
theorem schur_completion (v2 q2 cross w : ℝ) (h : cross = q2+w) :
    v2-cross = (v2-2*cross+q2)+w := by linarith

/-- Mean adjoint trace r from the S³ radial moment s. -/
theorem adjoint_variance (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (8/9 : ℝ)*(1-s) ≤ 1-((4*s-1)/3)^2 := by
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]

/-- The two radial Haar regimes combine into a uniform polynomial rate.
Here a is the small-κ lower, b the large-κ constant. -/
theorem radial_rate (κ x a b : ℝ) (hk : 0 ≤ κ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hs : κ ≤ 1 → a ≤ x)
    (hl : 1 ≤ κ → b ≤ κ*x) :
    a ≤ (1+κ)*x := by
  by_cases h : κ ≤ 1
  · have hx := le_trans ha (hs h)
    nlinarith [mul_nonneg hk hx, hs h]
  · have hk1 : 1 ≤ κ := le_of_lt (lt_of_not_ge h)
    have hbx := hl hk1
    have hx : 0 ≤ x := by
      by_contra! hn
      have hp : κ*x < 0 := mul_neg_of_pos_of_neg (by linarith) hn
      linarith
    nlinarith

/-- At independent sites, the expectation of a centered bilinear term
factorizes to zero. Finite-weight algebra underlying conditional product. -/
theorem centered_cross {ι η : Type*} (I : Finset ι) (J : Finset η)
    (p : ι → ℝ) (q : η → ℝ) (f : ι → ℝ) (g : η → ℝ)
    (hf : ∑ i ∈ I, p i*f i = 0) (hg : ∑ j ∈ J, q j*g j = 0) :
    ∑ i ∈ I, ∑ j ∈ J, (p i*f i)*(q j*g j) = 0 := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hf, hg, mul_zero]

/-- Averaging class lower bounds gives a per-site sum without a volume fee. -/
theorem color_average {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (a x : ℝ) (h : ∀ i ∈ I, a*f i ≤ x) :
    a * (∑ i ∈ I, f i) ≤ (I.card : ℝ)*x := by
  rw [Finset.mul_sum]
  calc
    ∑ i ∈ I, a*f i ≤ ∑ i ∈ I, x := Finset.sum_le_sum h
    _ = (I.card : ℝ)*x := by simp

/-- The narrower signed-mass window leaves half the orbit gap. -/
theorem signed_mass_reserve (g err e : ℝ) (h : g-err ≤ e)
    (herr : err ≤ g/2) : g/2 ≤ e := by linarith

#print axioms diagonal_floor
#print axioms schur_completion
#print axioms adjoint_variance
#print axioms radial_rate
#print axioms centered_cross
#print axioms color_average
#print axioms signed_mass_reserve
end AllVOrbitQuadraticGap
