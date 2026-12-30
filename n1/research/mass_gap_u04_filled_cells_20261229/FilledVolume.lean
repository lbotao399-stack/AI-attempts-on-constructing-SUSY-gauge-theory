import XuGap.FilledCap

/-!
# Summability against the number of roots in four dimensions
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {S : Scale} (O : Onset S)

def Onset.density : ℝ :=
  (∑ l ∈ Finset.range O.start, exp (4*S.d l) * O.mixed l) + (1 - exp (-log 3))⁻¹

theorem Onset.density_nn : 0 ≤ O.density := by
  have ht : exp (-log 3) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (log_nonneg (by norm_num)))
  exact add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (exp_pos _).le (O.mixed_pos i).le) (inv_nonneg.mpr (sub_nonneg.mpr ht))

theorem Onset.tail {l : ℕ} (h : O.start ≤ l) :
    exp (4*S.d l) * O.mixed l ≤ exp (-log 3 * l) := by
  rw [Onset.mixed, if_neg (not_lt_of_ge h), ← exp_add]
  exact exp_le_exp.mpr (by linarith [O.volume l h, S.lower l])

theorem Onset.sums (s : Finset ℕ) :
    ∑ l ∈ s, exp (4*S.d l) * O.mixed l ≤ O.density := by
  unfold Onset.density
  rw [← Finset.sum_filter_add_sum_filter_not s (fun l => l < O.start)]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
  · intro l h
    exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  · intro l _ _
    exact mul_nonneg (exp_pos _).le (O.mixed_pos l).le
  · refine le_trans ?_ (finite_decay (s.filter (fun l => ¬l < O.start)) (log_pos (by norm_num : (1:ℝ) < 3)))
    exact Finset.sum_le_sum fun l h => O.tail (le_of_not_gt (Finset.mem_filter.mp h).2)

theorem Onset.volume_bound (s : Finset ℕ) (f : ℕ → ℝ) {V b : ℝ}
    (hV : 0 ≤ V) (hb : 0 ≤ b)
    (hf : ∀ l ∈ s, f l ≤ V * exp (4*S.d l) * (b * O.mixed l)) :
    ∑ l ∈ s, f l ≤ V * b * O.density := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (O.sums s) (mul_nonneg hV hb))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l hl => (hf l hl).trans_eq (by ring)

#print axioms XuGap.Filled.Onset.density
#print axioms XuGap.Filled.Onset.density_nn
#print axioms XuGap.Filled.Onset.tail
#print axioms XuGap.Filled.Onset.sums
#print axioms XuGap.Filled.Onset.volume_bound

end XuGap.Filled
