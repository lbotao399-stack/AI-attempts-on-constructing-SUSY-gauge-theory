import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CellPairs
set_option maxHeartbeats 1000000

/-!
The rows discarded to enforce broad escape can intersect the target.
Their cost is counted in the input trace. The old-site constraints
are imposed in common across the boxes, the matching constraint
separately in each box.
-/

variable {ι : Type*}

theorem one_large_line (s : Finset ι) (value : ι → ℝ) (head : ι → Bool) {δ : ℝ}
    (hd : 0 ≤ δ) (cap : (s.filter fun i ↦ head i).card ≤ 2)
    (large : ∀ i ∈ s, value i ≤ 1)
    (rest : ∀ i ∈ s, head i = false → value i ≤ δ) :
    ∑ i ∈ s, value i ≤ 2 + δ * s.card := by
  have upper : ∀ i ∈ s, value i ≤ (if head i then (1:ℝ) else 0) + δ := by
    intro i hi
    cases h : head i with
    | false => simp only [Bool.false_eq_true, if_false, zero_add]; exact rest i hi h
    | true => simp only [if_true]; exact (large i hi).trans (le_add_of_nonneg_right hd)
  have h := Finset.sum_le_sum upper
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  have c : ((s.filter fun i ↦ head i).card : ℝ) ≤ 2 := by exact_mod_cast cap
  linarith

theorem surviving_trace {M R δ kept : ℝ}
    (hR : 0 ≤ R) (size : 8 * M ≤ R)
    (crowding : M * δ ≤ 1 / 4)
    (lost : R ≤ kept + M * (2 + δ * R)) :
    R / 2 ≤ kept := by
  linarith [mul_le_mul_of_nonneg_right crowding hR]

theorem after_two_trims {J M ℓ R w : ℝ}
    (hj : 0 ≤ J) (hm : 0 ≤ M)
    (threshold : 128 * J * (2 * M + 2 + ℓ) ≤ R)
    (seen : R / 32 ≤ w + J * (2 * M + 2 + 2 * ℓ)) :
    R / 64 ≤ w := by
  linarith [mul_nonneg hj hm]

/-- Variant with a prescribed surviving fraction. -/
theorem weaker_trace {J M ℓ R w ν : ℝ}
    (hj : 0 ≤ J) (hm : 0 ≤ M)
    (threshold : 128 * J * (2 * M + 2 + ℓ) ≤ ν ^ 2 * R)
    (seen : ν ^ 2 * R / 32 ≤ w + J * (2 * M + 2 + 2 * ℓ)) :
    ν ^ 2 * R / 64 ≤ w := by
  linarith [mul_nonneg hj hm]

theorem local_trim {ν T a b : ℝ}
    (lower : 0 ≤ ν) (survive : ν * T ≤ a)
    (restrict : b ≤ T) : ν * b ≤ a :=
  (mul_le_mul_of_nonneg_left restrict lower).trans survive

#print axioms Overlap.CellPairs.one_large_line
#print axioms Overlap.CellPairs.surviving_trace
#print axioms Overlap.CellPairs.after_two_trims
#print axioms Overlap.CellPairs.weaker_trace
#print axioms Overlap.CellPairs.local_trim

end Overlap.CellPairs
