import XuGap.WardDefectThreshold
import XuGap.WardDefectRare

/-!
# Truncated low-count moments under the original positive-mass sea

All integrals are on the same normalized original positive probability.
Only the positive scalar on the right depends on the filter order.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.Measured.Sea
open XuGap.WardGram (kernel zero_pressure)
namespace XuGap.WardDefect

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) (p : ℕ) {h b : ℝ}

theorem observed (k d : ℕ) (hm : 0 < m) (hp : 0 < p) (hk : 0 < k) (hd : d ≤ k*(4*p))
    (hh : 0 < h) (hb : 0 < b) (hle : h ≤ b) :
    (∫ U, counted r m d k h U ∂law r m) ≤
      ((k*(4*p):ℕ):ℝ)^k * Real.sqrt ((h/b)^d) *
        mass r.beta m p (k*(4*p)) b r.geometry.n / total r.geometry.n r.beta m := by
  refine (compare_law r m p (k*(4*p)) b hm hp (counted_integrable r m d k hm hh)
    (fun U => counted_nn r m d k U h) ?_).2
  intro U hu
  rw [← zero_pressure r.beta U m hu hp,counted,portion,population]
  split
  next hn =>
    apply count_moment _ _ _ _ hp (by positivity) rfl hd hh.le hb hle
    · exact fun i hi => (Finset.mem_filter.mp hi).2
    · exact_mod_cast hn
  next =>
    rw [zero_mul]
    exact mul_nonneg (by positivity) (reference_nn _ _ _ _)

theorem four_low (hm : 0 < m) (hp : 0 < p) (hh : 0 < h) (hb : 0 < b) (hle : h/b ≤ 1/4) :
    (∫ U, counted r m 4 2 h U ∂law r m) ≤
      16 * (h/b)^2 * mass r.beta m p (8*p) b r.geometry.n / total r.geometry.n r.beta m := by
  refine (compare_law r m p (8*p) b hm hp (counted_integrable r m 4 2 hm hh)
    (fun U => counted_nn r m 4 2 U h) ?_).2
  intro U hu
  rw [← zero_pressure r.beta U m hu hp,counted,portion,population]
  split
  next hn =>
    apply rare _ _ hp hh.le hb hle
    · exact fun i hi => (Finset.mem_filter.mp hi).2
    · exact_mod_cast hn
  next =>
    rw [zero_mul]
    exact mul_nonneg (by positivity) (reference_nn _ _ _ _)

#print axioms XuGap.WardDefect.observed
#print axioms XuGap.WardDefect.four_low

end XuGap.WardDefect
