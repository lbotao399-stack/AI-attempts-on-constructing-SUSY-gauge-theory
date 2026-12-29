import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.WeakGraph
set_option maxHeartbeats 1000000

open Finset
variable {E : Type*} [NormedAddCommGroup E]

/-- A finite path already includes both traces chosen at each possible jump. -/
def cost (f : ℕ → E) (n : ℕ) : ℝ := ∑ i ∈ range n, ‖f (i+1) - f i‖

theorem cost_nonneg (f : ℕ → E) (n : ℕ) : 0 ≤ cost f n :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem cost_mono (f : ℕ → E) {m n : ℕ} (h : m ≤ n) : cost f m ≤ cost f n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => norm_nonneg _

theorem oscillation (f : ℕ → E) {i j n : ℕ} (h : i ≤ j) (k : j ≤ n) :
    ‖f j - f i‖ ≤ cost f n := by
  calc
    ‖f j - f i‖ = ‖∑ l ∈ Ico i j, (f (l+1)-f l)‖ := by rw [sum_Ico_sub f h]
    _ ≤ ∑ l ∈ Ico i j, ‖f (l+1)-f l‖ := norm_sum_le _ _
    _ ≤ cost f n := sum_le_sum_of_subset_of_nonneg
      (fun l hl => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hl).2 k))
      fun _ _ _ => norm_nonneg _

theorem anchor (f : ℕ → E) {i j n : ℕ} (h : i ≤ n) (k : j ≤ n) :
    ‖f j‖ ≤ ‖f i‖ + cost f n := by
  have step : ‖f j - f i‖ ≤ cost f n := by
    rcases le_total i j with r | r
    · exact oscillation f r k
    rw [norm_sub_rev]
    exact oscillation f r h
  calc
    ‖f j‖ = ‖f i + (f j - f i)‖ := by congr 1; abel
    _ ≤ ‖f i‖ + ‖f j - f i‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl step

theorem monotone_budget (f : ℕ → ℝ) (n : ℕ) (h : Monotone f) :
    cost f n = f n - f 0 := by
  unfold cost
  rw [←sum_range_sub f n]
  exact sum_congr rfl fun i _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (h (Nat.le_succ i)))]

theorem bounded_step (f : ℕ → ℝ) (v : ℝ) (hv : ∀ j, |f j| ≤ v) (i : ℕ) :
    ‖f (i+1) - f i‖ ≤ 2*v := by
  have a := norm_sub_le (f (i+1)) (f i)
  rw [Real.norm_eq_abs (f (i+1)), Real.norm_eq_abs (f i)] at a
  linarith [hv i, hv (i+1)]

variable [NormedSpace ℝ E]

/-- The same path estimate for a nonsmooth likelihood multiplying a smooth vector. -/
theorem product_cost (g : ℕ → ℝ) (f : ℕ → E) (n : ℕ) (A B : ℝ)
    (hg : ∀ i ≤ n, |g i| ≤ A) (hf : ∀ i ≤ n, ‖f i‖ ≤ B) :
    cost (fun i => g i • f i) n ≤ A * cost f n + B * cost g n := by
  unfold cost
  rw [mul_sum, mul_sum, ←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  have e :
      g (i+1) • f (i+1) - g i • f i =
      g (i+1) • (f (i+1)-f i) + (g (i+1) - g i) • f i := by
    rw [smul_sub, sub_smul]
    abel
  simp only [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs (g (i+1))]
  exact add_le_add (mul_le_mul_of_nonneg_right (hg (i+1) h) (norm_nonneg _))
    ((mul_le_mul_of_nonneg_left (hf i h.le) (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem mixed_cost (g : ℕ → ℝ) (f : ℕ → E) {n p : ℕ} (A : ℝ) (hp : p ≤ n)
    (hg : ∀ i ≤ n, |g i| ≤ A) :
    cost (fun i => g i • f i) n ≤ A * cost f n + (‖f p‖ + cost f n) * cost g n :=
  product_cost g f n A _ hg fun _ h => anchor f hp h

#print axioms Overlap.WeakGraph.cost
#print axioms Overlap.WeakGraph.cost_nonneg
#print axioms Overlap.WeakGraph.cost_mono
#print axioms Overlap.WeakGraph.oscillation
#print axioms Overlap.WeakGraph.anchor
#print axioms Overlap.WeakGraph.monotone_budget
#print axioms Overlap.WeakGraph.bounded_step
#print axioms Overlap.WeakGraph.product_cost
#print axioms Overlap.WeakGraph.mixed_cost

end Overlap.WeakGraph
