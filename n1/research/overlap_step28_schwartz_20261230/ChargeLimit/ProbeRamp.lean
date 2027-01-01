import ChargeLimit.ProbeInner

/-! The two estimates can be glued continuously without evaluating a boundary integral. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Insertion
variable {v : Space N → ℝ} {u : Mark N} {C a x l b y : ℝ}

lemma convex {r x y p q : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : r < 1 → |x| ≤ p) (ho : 0 < r → |x-y| ≤ q) :
    |x - r*y| ≤ p + q := by
  by_cases h0 : 0 < r
  · by_cases h1 : r < 1
    · rw [show x-r*y = (1-r)*x + r*(x-y) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hr.1)).trans (hi h1))
        ((mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (ho h0))
    rw [hr.2.antisymm (le_of_not_gt h1),one_mul]
    exact (ho h0).trans (le_add_of_nonneg_left hp)
  have h : r = 0 := (le_of_not_gt h0).antisymm hr.1
  rw [h,zero_mul,sub_zero]
  exact (hi (by rw [h]; exact zero_lt_one)).trans (le_add_of_nonneg_right hq)

end Insertion

end ChargeLimit.Thermal
