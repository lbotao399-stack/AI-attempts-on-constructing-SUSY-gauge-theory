import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Spatial
set_option maxHeartbeats 1000000

open Finset

variable {ι : Type*}

/-- A single ordinary label after the profile commutator. -/
def markCost (a h : ℝ) := a * (1 + a/h)

theorem finer_ratio (a h L : ℝ) (ap : 0 ≤ a) (hp : 0 < h) (lp : 1 ≤ L) :
    L * markCost (a/L) h ≤ markCost a h := by
  have lp' : 0 < L := by linarith
  have he : L * (a/L) = a := by rw [mul_div_cancel₀ _ lp'.ne']
  have hle : a/L ≤ a := (div_le_iff₀ lp').mpr (by nlinarith)
  unfold markCost
  rw [← mul_assoc,he]
  gcongr

theorem width_product (s : Finset ι) (h : ι → ℝ) (H a : ℝ)
    (ap : 0 < a) (au : a ≤ 1) (nh : 2 ≤ s.card)
    (pos : ∀ i ∈ s, 0 < h i) (bound : ∀ i ∈ s, h i ≤ H) :
    (∏ i ∈ s, markCost a (h i)) * (∏ i ∈ s, h i) ≤
      a^4 * (1+H/a)^s.card := by
  have hp : 0 ≤ H := by
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    exact (pos i hi).le.trans (bound i hi)
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ s, a^2 * (1+H/a) := by
      apply prod_le_prod
      · intro i hi
        have := pos i hi
        unfold markCost
        positivity
      intro i hi
      have hh := pos i hi
      have e : markCost a (h i) * h i = a * (h i + a) := by
        unfold markCost
        rw [mul_assoc, add_mul,one_mul,div_mul_cancel₀ _ hh.ne']
      rw [e]
      calc
        _ ≤ a * (H+a) := mul_le_mul_of_nonneg_left (add_le_add_right (bound i hi) _) ap.le
        _ = _ := by
          rw [sq,mul_assoc,mul_add a 1 (H/a),mul_one,mul_div_cancel₀ _ ap.ne']
          ring
    _ ≤ _ := by
      rw [prod_const, mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ap.le au (by omega)) (by positivity)

/-- A finite translation and coloring average pays for the whole eligible
sum. There is no factor involving the number of spatial cells. -/
theorem average_cover {κ : Type*} (sites : Finset ι) (tests : Finset κ)
    (v : ι → ℝ) (w : κ → ℝ) (f : κ → ι → ℝ) (c B : ℝ)
    (vp : ∀ i ∈ sites, 0 ≤ v i) (wp : ∀ j ∈ tests, 0 ≤ w j)
    (norm : ∑ j ∈ tests, w j = 1)
    (cov : ∀ i ∈ sites, c ≤ ∑ j ∈ tests, w j * f j i)
    (measured : ∀ j ∈ tests, (∑ i ∈ sites, f j i * v i) ≤ B) :
    c * ∑ i ∈ sites, v i ≤ B := by
  calc
    _ ≤ ∑ i ∈ sites, (∑ j ∈ tests, w j * f j i) * v i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (cov i hi) (vp i hi)
    _ = ∑ j ∈ tests, w j * ∑ i ∈ sites, f j i * v i := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ j ∈ tests, w j * B := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (measured j hj) (wp j hj)
    _ = B := by rw [← sum_mul,norm,one_mul]

/-- The nearest-neighbor weight cancels every width in its own bin. -/
theorem bin_cancellation (s : Finset ι) (v w : ι → ℝ) (h B C : ℝ)
    (vp : ∀ i ∈ s, 0 ≤ v i) (cp : 0 ≤ C)
    (price : h * ∑ i ∈ s, v i ≤ B) (weight : ∀ i ∈ s, w i^2 ≤ C*h) :
    (∑ i ∈ s, w i^2 * v i) ≤ C*B := by
  calc
    _ ≤ ∑ i ∈ s, C*h * v i := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (weight _ hi) (vp i hi)
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left price cp

#print axioms Overlap.Spatial.markCost
#print axioms Overlap.Spatial.finer_ratio
#print axioms Overlap.Spatial.width_product
#print axioms Overlap.Spatial.average_cover
#print axioms Overlap.Spatial.bin_cancellation

end Overlap.Spatial
