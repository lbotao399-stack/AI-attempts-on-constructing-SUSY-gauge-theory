import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace CompactGauge
open MeasureTheory Filter
open scoped ENNReal Topology

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y]

/-- One subsequence for countably many prescribed tests, including both
members of every pair of scales. The limit may depend on the test. -/
theorem common_subsequence (μ : Measure X) (g : ℕ → ℕ → X → Y) (l : ℕ → Y)
    (concentration : ∀ i : ℕ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun q => μ {x | ε ≤ dist (g i q x) (l i)}) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => g i (u n) x) atTop (𝓝 (l i)) := by
  let S (i n q : ℕ) := {x | (2 : ℝ)⁻¹ ^ n ≤ dist (g i q x) (l i)}
  have good (n : ℕ) : ∀ᶠ q in atTop, ∀ i ∈ Finset.range (n+1),
      μ (S i n q) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    exact ((concentration i _ (pow_pos (by norm_num) n)).eventually
      (gt_mem_nhds (ENNReal.pow_pos (by simp) n))).mono fun _ h => h.le
  obtain ⟨u, hu, h⟩ := extraction_forall_of_eventually good
  refine ⟨u, hu, ae_all_iff.mpr fun i => ?_⟩
  let bad (n : ℕ) := if i ≤ n then S i n (u n) else ∅
  have prob (n : ℕ) : μ (bad n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    unfold bad
    split
    · exact h n i (Finset.mem_range.mpr (Nat.lt_succ_of_le ‹i ≤ n›))
    · simp
  have finite : (∑' n, μ (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum prob)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  have hb : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ bad n :=
    measure_setOf_frequently_eq_zero (p := fun n x => x ∈ bad n) finite
  filter_upwards [hb] with x hx
  have ht : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hx, eventually_ge_atTop i, ht.eventually (gt_mem_nhds hε)] with n hn hin hnε
  have hsmall : ¬ (2 : ℝ)⁻¹ ^ n ≤ dist (g i (u n) x) (l i) := by
    simpa only [bad, if_pos hin, S, Set.mem_setOf_eq] using hn
  exact lt_trans (not_le.mp hsmall) hnε

end CompactGauge
