import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prices of marked entries

A price is charged once at a root. The same set of labels may
have many entries, many supports or many choices of flags. There
is no implicit division by the number of cells or by a factorial.
-/

noncomputable section
open Real
namespace XuGap.Filled

structure Entry (Λ : Type) where
  labels : Finset Λ
  cover : ℕ
  cost : ℝ
  nonneg : 0 ≤ cost

variable {Λ : Type}

/-- Support weight and one radius for each *distinct original label*. -/
def price (r a : ℝ) (x : Entry Λ) : ℝ :=
  r ^ x.labels.card * exp (a * x.cover) * x.cost

theorem price_nonneg {r : ℝ} (hr : 0 ≤ r) (a : ℝ) (x : Entry Λ) :
    0 ≤ price r a x :=
  mul_nonneg (mul_nonneg (pow_nonneg hr _) (exp_pos _).le) x.nonneg

theorem price_mono {r s a b : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hab : a ≤ b)
    (x : Entry Λ) : price r a x ≤ price s b x := by
  apply mul_le_mul_of_nonneg_right _ x.nonneg
  exact mul_le_mul (pow_le_pow_left₀ hr hrs _) (exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)) (exp_pos _).le
      (pow_nonneg (hr.trans hrs) _)

/-- A uniform estimate for an arbitrary finite set of attained orders. -/
theorem finite_geom (s : Finset ℕ) {z : ℝ} (hz : 0 ≤ z) (h : z < 1) :
    ∑ n ∈ s, z ^ n ≤ (1 - z)⁻¹ := by
  have H := hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hz] : |z| < 1)
  exact H.summable.sum_le_tsum s (fun n _ => pow_nonneg hz n) |>.trans_eq H.tsum_eq

theorem finite_decay (s : Finset ℕ) {b : ℝ} (hb : 0 < b) :
    ∑ n ∈ s, exp (-b * n) ≤ (1 - exp (-b))⁻¹ := by
  simp_rw [mul_comm (-b), Real.exp_nat_mul]
  exact finite_geom s (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))

/-- The one spare unit of cover exponent absorbs a four-dimensional
count of cells. The displayed numerical constant is deliberately loose. -/
theorem shell_cost {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 4 * exp (-x) ≤ 8 ^ 4 * exp (-(1/2) * x) := by
  have h : 1 + x ≤ 8 * exp (x/8) := by linarith [add_one_le_exp (x/8)]
  calc
    _ ≤ (8 * exp (x/8)) ^ 4 * exp (-x) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h _) (exp_pos _).le
    _ = _ := by rw [mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]; norm_num; ring_nf

#print axioms XuGap.Filled.Entry
#print axioms XuGap.Filled.price
#print axioms XuGap.Filled.price_nonneg
#print axioms XuGap.Filled.price_mono
#print axioms XuGap.Filled.finite_geom
#print axioms XuGap.Filled.finite_decay
#print axioms XuGap.Filled.shell_cost

end XuGap.Filled
