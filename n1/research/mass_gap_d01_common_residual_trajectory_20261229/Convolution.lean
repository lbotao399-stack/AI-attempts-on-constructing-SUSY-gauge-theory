import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CommonSea
set_option maxHeartbeats 1000000


/-! Uniform sums for the projected part of the integrated mass contact. -/

open Finset

def downCost (r : ℝ) (n : ℕ) := ∑ i ∈ range (n+1), r^(n-i)

theorem downCost_succ (r : ℝ) (n : ℕ) :
    downCost r (n+1) = r*downCost r n+1 := by
  unfold downCost
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have a := mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega, pow_succ']

theorem down_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ downCost r n :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg hr _)

theorem down_bounded {r : ℝ} (hr : 0 ≤ r) (h : r < 1) (n : ℕ) :
    downCost r n ≤ 1/(1-r) := by
  have a := sub_pos.mpr h
  rw [le_div_iff₀ a]
  induction n with
  | zero => simp [downCost]; linarith
  | succ n ih =>
    rw [downCost_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hr]

theorem double_bound {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (a : r < 1) (b : s < 1) (n : ℕ) :
    (∑ j ∈ range (n+1), r^(n-j)*downCost s j) ≤ 1/(1-r)*(1/(1-s)) := by
  calc
    _ ≤ ∑ j ∈ range (n+1), r^(n-j)*(1/(1-s)) := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (down_bounded hs b j) (pow_nonneg hr _)
    _ = downCost r n*(1/(1-s)) := by rw [downCost, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (down_bounded hr a n)
      (div_nonneg zero_le_one (sub_nonneg.mpr b.le))

theorem projected_cost {r s e : ℝ} {n : ℕ} {F : ℕ → ℕ → ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (a : r < 1) (b : s < 1) (he : 0 ≤ e)
    (h : ∀ j ≤ n, ∀ i ≤ j, F j i ≤ e*r^(n-j)*s^(j-i)) :
    (∑ j ∈ range (n+1), ∑ i ∈ range (j+1), F j i) ≤ e*(1/(1-r)*(1/(1-s))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (double_bound hr hs a b n) he)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc, downCost, mul_sum]
  exact sum_le_sum fun i hi => h j (Nat.le_of_lt_succ (mem_range.mp hj)) i
    (Nat.le_of_lt_succ (mem_range.mp hi))

theorem full_product_normalization {M Z e c : ℝ} (hM : 0 < M) (he : 0 ≤ e)
    (hz : Z ≤ c*Real.sqrt M) :
    Z*(e/M)*Real.sqrt M ≤ c*e := by
  calc
    _ ≤ c*Real.sqrt M*(e/M)*Real.sqrt M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (div_nonneg he hM.le))
        (Real.sqrt_nonneg _)
    _ = c*e*(Real.sqrt M)^2/M := by ring
    _ = _ := by rw [Real.sq_sqrt hM.le, mul_div_cancel_right₀ _ hM.ne']

#print axioms Overlap.CommonSea.downCost
#print axioms Overlap.CommonSea.downCost_succ
#print axioms Overlap.CommonSea.down_nonneg
#print axioms Overlap.CommonSea.down_bounded
#print axioms Overlap.CommonSea.double_bound
#print axioms Overlap.CommonSea.projected_cost
#print axioms Overlap.CommonSea.full_product_normalization

end Overlap.CommonSea
