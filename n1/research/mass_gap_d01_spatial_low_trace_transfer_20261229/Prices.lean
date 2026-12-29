import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Trace
set_option maxHeartbeats 1000000

open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Dropping the unused columns loses one inverse factor per index. -/
theorem omitted (s t : Finset ι) (sub : t ⊆ s) (z : ι → ℝ) (δ : ℝ)
    (pos : ∀ i ∈ s, 0 < z i) (cap : ∀ i ∈ s \ t, (z i)⁻¹ ≤ δ) :
    (∏ i ∈ t, z i) ≤ (∏ i ∈ s, z i) * δ^(s.card - t.card) := by
  have zp : 0 < ∏ i ∈ s \ t, z i := prod_pos fun i hi => pos _ (mem_sdiff.mp hi).1
  have pay : (∏ i ∈ s \ t, z i)⁻¹ ≤ δ^(s.card-t.card) := by
    rw [← card_sdiff sub,← prod_const,← prod_inv_distrib]
    exact prod_le_prod (fun i hi => (inv_pos.mpr (pos i (mem_sdiff.mp hi).1)).le) cap
  have zn : 0 ≤ ∏ i ∈ s, z i := prod_nonneg fun i hi => (pos i hi).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left pay zn)
  rw [← prod_sdiff sub, mul_comm _ (∏ i ∈ t, z i),mul_assoc,mul_inv_cancel₀ zp.ne',mul_one]

/-- Recovered minors spend one free row on each sign per omission.
The number of slots in the held output does not multiply the exponent. -/
theorem per_column (M δ ρ : ℝ) (h : ℕ) :
    M * δ^h * (ρ⁻¹)^(2*h) = M * (δ / ρ^2)^h := by
  rw [pow_mul, inv_pow, div_eq_mul_inv,mul_pow,mul_assoc]

theorem two_halves (x y a b A B : ℝ)
    (aa : 0 ≤ a) (ba : 0 ≤ b)
    (xn : x^2 ≤ a * A^2) (yn : y^2 ≤ b * B^2) :
    x*y ≤ (a+b)/2 * |A * B| := by
  have h := mul_le_mul xn yn (sq_nonneg y) (mul_nonneg aa (sq_nonneg _))
  have k : (x*y)^2 ≤ ((a+b)/2 * |A * B|)^2 := by
    rw [mul_pow, mul_pow ((a+b)/2),sq_abs,mul_pow]
    linarith only [h,mul_nonneg (sq_nonneg (a-b)) (mul_nonneg (sq_nonneg A) (sq_nonneg B))]
  have p : 0 ≤ (a+b)/2 * |A * B| := by positivity
  nlinarith

/-- The inverse square price on a set of volume t^4 in four
dimensions. The near sum can include the site at distance zero. -/
theorem split_volume (t C near far : ℝ)
    (tp : 0 < t) (left : near ≤ C*t^2) (right : t^2*far ≤ C*t^4) :
    near + far ≤ 2*C*t^2 := by
  have h : far ≤ C*t^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
    exact right.trans_eq (by ring)
  linarith

#print axioms Overlap.Trace.omitted
#print axioms Overlap.Trace.per_column
#print axioms Overlap.Trace.two_halves
#print axioms Overlap.Trace.split_volume

end Overlap.Trace
