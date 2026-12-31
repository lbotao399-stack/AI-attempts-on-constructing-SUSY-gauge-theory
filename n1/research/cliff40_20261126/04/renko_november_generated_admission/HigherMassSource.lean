import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace HigherMassSource

theorem compact_disc_scalar (t g : ℝ) (hg : 0 < g) (_ht : 0 ≤ t)
    (hr : t ≤ g/32) :
    0 < g-t ∧ 6*t/(g-t) ≤ 6/31 := by
  have hgt : 0 < g-t := by linarith
  refine ⟨hgt, (div_le_iff₀ hgt).mpr ?_⟩
  linarith

theorem exponential_majorant (u : ℝ) (_hu : 0 ≤ u) (hh : u ≤ 6/31) :
    Real.exp u ≤ 31/25 := by
  have hp : 0 < 1-u := by linarith
  have he : 1-u ≤ Real.exp (-u) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u)
  rw [Real.exp_neg] at he
  have hx : 0 < Real.exp u := Real.exp_pos _
  have hm : (1-u)*Real.exp u ≤ 1 := by
    exact (le_div_iff₀ hx).mp (by simpa only [one_div] using he)
  have hh2 : (25/31:ℝ) ≤ 1-u := by linarith
  have h := (mul_le_mul_of_nonneg_right hh2 hx.le).trans hm
  linarith

theorem disk_floor (z : ℝ) (hz : |z-1| ≤ 6/25) : 19/25 ≤ z := by
  linarith [(abs_le.mp hz).1]

theorem log_transfer_constant (C h : ℝ) (_hc : 0 ≤ C) (_hh : 0 ≤ h)
    (H D : ℝ) (h1 : H ≤ (31/25)*C*h) (h2 : D ≤ (25/19)*H) :
    D ≤ (31/19)*C*h := by
  calc
    D ≤ (25/19)*H := h2
    _ ≤ (25/19)*((31/25)*C*h) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = (31/19)*C*h := by ring

/-- Positive Cauchy radii r_i = R a_i/n spend exactly one total ball. -/
theorem allocated_radii {ι : Type*} [Fintype ι] (a : ι → ℝ) (R n : ℝ)
    (hn : n ≠ 0) (hs : ∑ i, a i = n) :
    ∑ i, R*a i/n = R := by
  simp_rw [div_eq_mul_inv, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hs, mul_inv_cancel₀ hn, mul_one]

theorem product_rate (k l : ℕ) (β : ℝ) :
    β^k * β^l = β^(k+l) := by rw [pow_add]

/-- Cut gap: the removed longest edge lies on or exceeds every edge of
the diameter path, so the sum over at most n-1 edges is bounded. -/
theorem mst_cut_rate (R d n s : ℝ) (hn : 0 < n-1) (hs : 0 ≤ s)
    (hR : R ≤ (n-1)*d) :
    Real.exp (-s*d) ≤ Real.exp (-s*R/(n-1)) := by
  apply Real.exp_le_exp.mpr
  have hh : R/(n-1) ≤ d := (div_le_iff₀ hn).mpr (by simpa [mul_comm] using hR)
  have hmul := mul_le_mul_of_nonneg_left hh hs
  rw [← mul_div_assoc] at hmul
  simpa only [neg_div, neg_mul] using neg_le_neg hmul

theorem anchor_reserve (R d0 dsum n δ : ℝ)
    (hn : 0 < n-1) (hδ : 0 ≤ δ)
    (h1 : d0 ≤ (n-1)*R) (h2 : dsum ≤ (n-1)*R) :
    Real.exp (-δ*R) ≤
      Real.exp (-(δ/(2*(n-1)))*d0) * Real.exp (-(δ/(2*(n-1)))*dsum) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp : 0 < 2*(n-1) := by linarith
  have hsum : d0+dsum ≤ (2*(n-1))*R := by linarith
  have h := mul_le_mul_of_nonneg_left hsum (div_nonneg hδ hp.le)
  have eq : δ/(2*(n-1))*(2*(n-1)*R)=δ*R := by field_simp [ne_of_gt hp]
  rw [eq] at h
  rw [mul_add] at h
  linarith

theorem positive_hull_slack (s lam n : ℝ) (hn : 0 < n-1) :
    0 < s/(n-1)-(n-1)*lam ↔ lam < s/(n-1)^2 := by
  have hh : 0 < (n-1)^2 := by positivity
  constructor
  · intro h
    apply (lt_div_iff₀ hh).2
    have h' : (n-1)*lam < s/(n-1) := by linarith
    have e := (lt_div_iff₀ hn).mp h'
    nlinarith
  · intro h
    have e := (lt_div_iff₀ hh).mp h
    have h' : (n-1)*lam < s/(n-1) := (lt_div_iff₀ hn).mpr (by nlinarith)
    linarith

theorem window_alarm_factor (β b s R n : ℝ)
    (_hb : 0 ≤ b) (_hβ : 0 ≤ β) (hn : 1 ≤ n-1) (hsR : 0 ≤ s*R)
    (hwin : s*R ≤ b*β/2) :
    Real.exp (-b*β) ≤ Real.exp (-b*β/2) * Real.exp (-(s*R/(n-1))) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp : 0 < n-1 := by linarith
  have he : s*R/(n-1) ≤ s*R := (div_le_iff₀ hp).mpr (by nlinarith)
  linarith

/-- Normalized finite moment products: telescope with one difference per
partition block.  The physical rate and A^n are factored out separately. -/
theorem telescope_unit_products (a b : ℕ → ℝ) (e : ℝ) (he : 0 ≤ e)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (hd : ∀ i, |a i-b i| ≤ e) (n : ℕ) :
    |(∏ i ∈ Finset.range n, a i)-(∏ i ∈ Finset.range n, b i)| ≤ n*e := by
  have hprod : ∀ m : ℕ, |∏ i ∈ Finset.range m, b i| ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, abs_mul]
      calc
        _ ≤ 1*1 := mul_le_mul ih (hb m) (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have eq : (∏ i ∈ Finset.range n, a i)*a n-(∏ i ∈ Finset.range n,b i)*b n =
        ((∏ i ∈ Finset.range n,a i)-(∏ i ∈ Finset.range n,b i))*a n+
        (∏ i ∈ Finset.range n,b i)*(a n-b n) := by ring
    rw [eq]
    calc
      _ ≤ |((∏ i ∈ Finset.range n,a i)-(∏ i ∈ Finset.range n,b i))*a n|+
          |(∏ i ∈ Finset.range n,b i)*(a n-b n)| := abs_add_le _ _
      _ ≤ n*e*1+1*e := by
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul ih (ha n) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) he))
          (mul_le_mul (hprod n) (hd n) (abs_nonneg _) (by norm_num))
      _ = (n+1:ℕ)*e := by push_cast; ring

end HigherMassSource
#print axioms HigherMassSource.compact_disc_scalar
#print axioms HigherMassSource.exponential_majorant
#print axioms HigherMassSource.disk_floor
#print axioms HigherMassSource.log_transfer_constant
#print axioms HigherMassSource.allocated_radii
#print axioms HigherMassSource.product_rate
#print axioms HigherMassSource.mst_cut_rate
#print axioms HigherMassSource.anchor_reserve
#print axioms HigherMassSource.positive_hull_slack
#print axioms HigherMassSource.window_alarm_factor
#print axioms HigherMassSource.telescope_unit_products
