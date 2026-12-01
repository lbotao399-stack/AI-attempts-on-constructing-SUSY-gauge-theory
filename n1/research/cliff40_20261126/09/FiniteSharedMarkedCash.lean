import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace FiniteSharedMarkedCash

/-- Each matching in the Gaussian Wick square costs at most the squared
product of diagonal square roots, from the covariance Cauchy bound. -/
theorem matching_bound {n : ℕ} (d : Fin n → ℝ) (D : Fin n → Fin n → ℝ)
    (hD : ∀ i j, |D i j| ≤ d i * d j)
    (s : Equiv.Perm (Fin n)) :
    ∏ i, |D i (s i)| ≤ (∏ i, d i)^2 := by
  calc
    _ ≤ ∏ i, d i * d (s i) := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hD i (s i))
    _ = (∏ i, d i) * ∏ i, d (s i) := Finset.prod_mul_distrib
    _ = (∏ i, d i)^2 := by
      rw [Equiv.prod_comp s d]
      ring

/-- A zero projected covariance row makes every such matching vanish. -/
theorem zero_row_match {n : ℕ} (D : Fin n → Fin n → ℝ)
    (i : Fin n) (hD : ∀ j, D i j = 0) (s : Equiv.Perm (Fin n)) :
    ∏ j, D j (s j) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hD (s i))

/-- Value polynomial budget in the literal native charge. -/
theorem power_charge (A c : ℝ) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (p r : ℕ) (hpr : p ≤ r) :
    (A*c)^p ≤ (1+A)^r * (1+c)^r := by
  have h1 : A*c ≤ (1+A)*(1+c) := by nlinarith
  have h2 : 1 ≤ (1+A)*(1+c) := by nlinarith
  calc
    _ ≤ ((1+A)*(1+c))^p := pow_le_pow_left₀ (mul_nonneg hA hc) h1 _
    _ ≤ ((1+A)*(1+c))^r := pow_le_pow_right₀ h2 hpr
    _ = _ := mul_pow _ _ _

/-- The polynomial native price adds the marked degree to the old exponent. -/
theorem price_raise (p c : ℝ) (k r : ℕ) :
    (p*(1+c)^k)*(1+c)^r = p*(1+c)^(k+r) := by
  rw [pow_add, mul_assoc]

/-- The rescaled marked atoms fit their own positive tariff allocation. -/
theorem marker_share (D θ : ℝ) (hD : 0 ≤ D) (hθ : 0 ≤ θ) :
    min 1 (θ/(1+D))*D ≤ θ := by
  have hpos : 0 < 1+D := by linarith
  calc
    _ ≤ θ/(1+D)*D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD
    _ ≤ θ := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hpos).mpr (by nlinarith)

/-- At least one genuine base atom is required in a packet-free marked
spell; amplification yields one factor R to remove at extraction. -/
theorem base_extract (R τ : ℝ) (hR : 1 ≤ R) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (q k r : ℕ) (hq : 1 ≤ q) (hk : k ≤ r) :
    R * τ^r ≤ R^q * τ^k := by
  have hr : R ≤ R^q := by
    simpa using (pow_le_pow_right₀ hR hq)
  have ht : τ^r ≤ τ^k := pow_le_pow_of_le_one hτ.le hτ1 hk
  exact mul_le_mul hr ht (pow_nonneg hτ.le _) (pow_nonneg (by linarith) _)

/-- Literal native tree numerical margin from the three allocated shares. -/
theorem tree_margin (v δ θ : ℝ) (hv : 0 < v) (hδ : 0 < δ)
    (_hθ : 0 ≤ θ) (h : θ ≤ δ/(128*v)) :
    4*v*(3*θ)/δ ≤ (3:ℝ)/32 := by
  have hmul : θ*(128*v) ≤ δ := (le_div_iff₀ (by positivity)).mp h
  apply (div_le_iff₀ hδ).mpr
  nlinarith

#print axioms matching_bound
#print axioms zero_row_match
#print axioms power_charge
#print axioms price_raise
#print axioms marker_share
#print axioms base_extract
#print axioms tree_margin

end FiniteSharedMarkedCash
