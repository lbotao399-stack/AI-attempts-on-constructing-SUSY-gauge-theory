import ChargeLimit.Bulk.Backward

/-! A fixed sampling grid in [1/2,1] and the rescaled Taylor polynomial. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open DiskJet (Region coefficient)
variable {n m k j : ℕ} {A B M : ℝ} {x : ℂ} {f g : ℂ → ℂ}

def sample (n j : ℕ) : ℝ := (n+j : ℝ)/(2*n)

lemma sample_bounds (hj : j < n) : 1/2 ≤ sample n j ∧ sample n j ≤ 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh : (j:ℝ) < n := by exact_mod_cast hj
  rw [sample,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith

lemma sample_pos (hj : j < n) : 0 < sample n j :=
  lt_of_lt_of_le (by norm_num) (sample_bounds hj).1

def approxAt (f : ℂ → ℂ) (n : ℕ) (r : ℂ) :=
  ∑ k ∈ Finset.range n, (coefficient f k / (2*(n:ℂ))^k) * r^k

lemma approx_diff (f : ℂ → ℂ) (n : ℕ) : (fwdDiff 1)^[n] (approxAt f n) = 0 :=
  fwdDiff_iter_sum_mul_pow_eq_zero _

lemma approx_zero (f : ℂ → ℂ) (hn : 0 < n) : approxAt f n 0 = f 0 := by
  rw [approxAt,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · rw [pow_zero,pow_zero,div_one,mul_one]
    rfl
  intro k _ hk
  rw [zero_pow hk,mul_zero]

lemma approx_sample (f : ℂ → ℂ) (n j : ℕ) :
    approxAt f n (0 + n + j) =
      ∑ k ∈ Finset.range n, (sample n j:ℂ)^k * coefficient f k := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [sample,zero_add]
  push_cast
  rw [div_pow]
  ring

end ChargeLimit.Bulk
