import TargetReconstruction.Energy.Real.Both
import TargetReconstruction.Energy.Slope.Average

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Mean.lean` (#2558, Guo Shaoyang).

 Integrate on the same inner interval before choosing any secondary subsequence. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P : ℕ → ℕ → ℂ → ℂ}

theorem real_integrable_sample (g : RealData X) (s : PairLimit X c D P) (hc : StrictMono c)
    (i : ℕ) : IntegrableOn (sampleLoss X D P 1 i) (coreWindow X) :=
  ((real_on_clip g s hc i (real_core_width g).le (real_core_sub g) continuous_id).1).add
    ((real_lower_clip g s hc i).1.mono_set (real_core_sub g))

theorem real_mean (g : RealData X) (pos : Vanishes (positiveLoss X)) (s : PairLimit X c D P) (hc : StrictMono c) :
    Tendsto (fun i => ∫ x in coreWindow X, sampleLoss X D P 1 i x) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact .of_forall fun i => hb.trans_le (integral_nonneg (sample_nn X D P 1 i))
  intro ε he
  have e : 0 < ε/2 := half_pos he
  filter_upwards [real_small_limits g e, pos _ e] with i k u
  have v := real_on_clip g s hc i (real_core_width g).le (real_core_sub g) continuous_id
  have w := (real_lower_clip g s hc i).1
  have p : (∫ x in coreWindow X, clip (velocity X D P 1 i x)) ≤ ε/2 :=
    le_of_tendsto v.2 (hc.tendsto_atTop.eventually u)
  have n : (∫ x in coreWindow X, clip (-velocity X D P 1 i x)) < ε/2 :=
    lt_of_le_of_lt (setIntegral_mono_set w (.of_forall fun _ => clip_nonneg _)
      (.of_forall fun _ => @real_core_sub _ g _)) (k hc s)
  unfold sampleLoss
  have v' : IntegrableOn (fun x => clip (velocity X D P 1 i x)) (coreWindow X) := v.1
  rw [integral_add v' (w.mono_set (real_core_sub g))]
  exact (add_lt_add_of_le_of_lt p n).trans_eq (add_halves ε)

theorem real_mean_enorm (g : RealData X) (pos : Vanishes (positiveLoss X)) (s : PairLimit X c D P) (hc : StrictMono c) :
    Tendsto (fun i => ∫⁻ x in coreWindow X, ‖sampleLoss X D P 1 i x‖ₑ) atTop (𝓝 0) := by
  have v := ENNReal.tendsto_ofReal (real_mean g pos s hc)
  rw [ENNReal.ofReal_zero] at v
  apply v.congr
  intro i
  rw [ofReal_integral_eq_lintegral_ofReal (real_integrable_sample g s hc i)
    (.of_forall (sample_nn X D P 1 i))]
  exact lintegral_congr fun x => (Real.enorm_eq_ofReal (sample_nn X D P 1 i x)).symm

end RealSlopes
