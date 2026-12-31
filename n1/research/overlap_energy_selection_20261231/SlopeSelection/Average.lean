import SlopeSelection.Transfer

/-! Clipped convergence in mean on a fixed inner interval.
The cutoff sequence is still arbitrary among the joint extractions. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}


def sampleLoss (X : Model) (D P d : ℕ → ℕ → ℂ → ℂ) (i : ℕ) (x : ℝ) :=
  clip (velocity X D P d i x) + clip (-velocity X D P d i x)

theorem sample_nn (X : Model) (D P d : ℕ → ℕ → ℂ → ℂ) (i : ℕ) (x : ℝ) :
    0 ≤ sampleLoss X D P d i x := add_nonneg (clip_nonneg _) (clip_nonneg _)

theorem integrable_sample (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c)
    (i : ℕ) : IntegrableOn (sampleLoss X D P d i) (coreWindow X) :=
  ((on_clip g s hc i (core_width g).le (core_sub g) continuous_id).1).add
    ((lower_clip g s hc i).1.mono_set (core_sub g))

theorem mean (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c) :
    Tendsto (fun i => ∫ x in coreWindow X, sampleLoss X D P d i x) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact .of_forall fun i => hb.trans_le (integral_nonneg (sample_nn X D P d i))
  intro ε he
  have e : 0 < ε/2 := half_pos he
  filter_upwards [small_limits g e, positive_vanishes g _ e] with i k u
  have v := on_clip g s hc i (core_width g).le (core_sub g) continuous_id
  have w := (lower_clip g s hc i).1
  have p : (∫ x in coreWindow X, clip (velocity X D P d i x)) ≤ ε/2 :=
    le_of_tendsto v.2 (hc.tendsto_atTop.eventually u)
  have n : (∫ x in coreWindow X, clip (-velocity X D P d i x)) < ε/2 :=
    lt_of_le_of_lt (setIntegral_mono_set w (.of_forall fun _ => clip_nonneg _)
      (.of_forall fun _ => @core_sub _ g _)) (k hc s)
  unfold sampleLoss
  have v' : IntegrableOn (fun x => clip (velocity X D P d i x)) (coreWindow X) := v.1
  rw [integral_add v' (w.mono_set (core_sub g))]
  exact (add_lt_add_of_le_of_lt p n).trans_eq (add_halves ε)

theorem mean_enorm (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c) :
    Tendsto (fun i => ∫⁻ x in coreWindow X, ‖sampleLoss X D P d i x‖ₑ) atTop (𝓝 0) := by
  have v := ENNReal.tendsto_ofReal (mean g s hc)
  rw [ENNReal.ofReal_zero] at v
  apply v.congr
  intro i
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_sample g s hc i)
    (.of_forall (sample_nn X D P d i))]
  exact lintegral_congr fun x => (Real.enorm_eq_ofReal (sample_nn X D P d i x)).symm

end SlopeSelection

#print axioms SlopeSelection.sample_nn
#print axioms SlopeSelection.integrable_sample
#print axioms SlopeSelection.mean
#print axioms SlopeSelection.mean_enorm
