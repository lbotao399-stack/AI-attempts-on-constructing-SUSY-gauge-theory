import TargetReconstruction.Energy.Real.Mean
import TargetReconstruction.Energy.Slope.Common

/-!
Choose the cutoffs and periods before the coupling. The positive lower bound
on real slopes turns small limiting readings into eventual energy bounds on
the original cutoffs from the extraction.
-/

open Filter Topology Set MeasureTheory
open LatticeDag SlopeSelection Recon.Family

namespace RealSlopes

-- The untyped subsequence `s` below has domain ℕ, as do `c` and `q`.
local notation "StrictMono" => @StrictMono ℕ ℕ _ _

theorem real_fixed {X : Energy.Model} (g : RealSlopes.RealData X) (pos : Vanishes (positiveLoss X)) :
    ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧ ∃ H r : ℕ → ℝ → ℝ,
      ∀ᵐ x ∂volume.restrict (coreWindow X), x ∈ Ioo X.lo X.hi ∧
        (∀ i, 0 < r i x ∧ r i x ≤ 1 ∧ Tendsto (fun j => (X.F i (c j) x).re) atTop (𝓝 (Real.exp (-(X.V i * H i x)))) ∧ Tendsto (fun j => X.rat i (c j) x) atTop (𝓝 (r i x))) ∧
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ j in atTop, |X.en (q n) (c j) x| ≤ ε) ∧
        ∃ s, StrictMono s ∧ ∃ B, ∀ n, H (q (s n)) x ≤ B := by
  obtain ⟨c, hc, D, P, s⟩ := real_extract g id
  change PairLimit X c D P at s
  have hm : TendstoInMeasure (volume.restrict (coreWindow X))
      (sampleLoss X D P 1) atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun i => (real_integrable_sample g s hc i).aestronglyMeasurable) aestronglyMeasurable_const ?_
    simpa [eLpNorm_one_eq_lintegral_enorm] using real_mean_enorm g pos s hc
  obtain ⟨q, hq, he⟩ := hm.exists_seq_tendsto_ae
  obtain ⟨θ, hθ, C, hC, k⟩ := real_moment g
  have u := bounded_further (real_deficit_meas g s) hθ hC (k s) q
  obtain ⟨a, ha, b, _, band⟩ := real_rates g
  refine ⟨c, q, hc, hq, deficit X D, share D P, ?_⟩
  filter_upwards [he, ae_restrict_of_ae_restrict_of_subset (real_core_sub g)
    ((ae_all_iff.2 (seen_ae g s hc)).and u)] with x tx m
  have hx := (m.1 0).1
  have seen := fun i => (m.1 i).2
  refine ⟨hx, fun i => ⟨(seen i).pos, (seen i).upper, (seen i).vacuum, (seen i).ratio⟩, ?_, m.2⟩
  have td : Tendsto (fun n => reading X D P 1 (q n) x) atTop (𝓝 0) :=
    recover (u := fun n => factor D P 1 (q n) x)
      (show 0 < 4 * Real.pi ^ 2 / 3 / 2 by positivity)
      (fun n => (unit_bounds (q n) (seen (q n)).pos (seen (q n)).upper).1) tx
  intro ε hε
  filter_upwards [td.abs.eventually_lt_const (show |(0 : ℝ)| < a * ε by rw [abs_zero]; exact mul_pos ha hε)] with n hn
  filter_upwards [(seen (q n)).sensed.abs.eventually_lt_const hn] with j hj
  obtain ⟨v, hv, eq⟩ := band (q n) (c j) x hx
  rw [eq, abs_mul, abs_of_pos (ha.trans_le hv.1)] at hj
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hv.1 (abs_nonneg _)).trans hj.le) ha

end RealSlopes
