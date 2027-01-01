import ChargeLimit.Bulk.Samples

/-! A discrete lower estimate for a holomorphic function which may have zeros throughout the real interval. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open DiskJet (Region coefficient)
variable {n m k j : ℕ} {A B M : ℝ} {x : ℂ} {f g : ℂ → ℂ}

def samples (f : ℂ → ℂ) (n : ℕ) := ∑ j ∈ Finset.range n, ‖f (sample n j)‖

lemma sample_error (h : Region f 1 64 M) (hj : j < n) :
    ‖f (sample n j) - approxAt f n (0+n+j)‖ ≤ M * (1/32)^n := by
  have hu : ‖(sample n j:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sample_pos hj)]
    exact (sample_bounds hj).2
  have hm := (norm_nonneg _).trans h.center.2
  rw [approx_sample]
  refine (h.taylor n (by linarith)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hm
  apply pow_le_pow_left₀ (by positivity)
  linarith

lemma extrapolate (h : Region f 1 64 M) (hn : 0 < n) :
    ‖f 0‖ ≤ 8^n * samples f n + M * (1/4)^n := by
  have hm := (norm_nonneg _).trans h.center.2
  have hs : 0 ≤ samples f n := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu (j : ℕ) (hj : j < n) : ‖approxAt f n (0+n+j)‖ ≤ samples f n + M * (1/32)^n := by
    have hd := Finset.single_le_sum (f:=fun i => ‖f (sample n i)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj)
    rw [add_comm (samples f n)]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ hd)
    rw [norm_sub_rev]
    exact sample_error h hj
  have hh := backward (approx_diff f n) (by positivity) hu
  rw [approx_zero f hn,← mul_pow,mul_add,mul_left_comm _ M,← mul_pow] at hh
  norm_num at hh
  exact hh

end ChargeLimit.Bulk
