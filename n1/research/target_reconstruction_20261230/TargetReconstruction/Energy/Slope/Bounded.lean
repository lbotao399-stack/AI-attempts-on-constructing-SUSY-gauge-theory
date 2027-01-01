import TargetReconstruction.Energy.Slope.Speed

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Bounded.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 Only bounded observables cross the cutoff limit. No integrability
of either the untruncated slope or the energy is needed here. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}


theorem clip_bound (x : ℝ) : ‖clip x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (clip_nonneg x)]
  exact clip_le_one x

theorem on_clip (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c)
    (i : ℕ) {l r : ℝ} (h : l ≤ r) (sub : Icc l r ⊆ Icc X.lo X.hi)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => clip (f (velocity X D P d i x))) (Icc l r) ∧
    Tendsto (fun j => ∫ x in l..r, clip (f (speed X i (c j) x))) atTop
      (𝓝 (∫ x in Icc l r, clip (f (velocity X D P d i x)))) := by
  have m (j : ℕ) : AEStronglyMeasurable (fun x => clip (f (speed X i (c j) x)))
      (volume.restrict (Icc l r)) :=
    ((clip_cont.comp hf).comp_continuousOn ((speed_cont g i (c j)).mono sub)).aestronglyMeasurable
      measurableSet_Icc
  have a : ∀ᵐ x ∂volume.restrict (Icc l r), Tendsto
      (fun j => clip (f (speed X i (c j) x))) atTop (𝓝 (clip (f (velocity X D P d i x)))) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (almost_at g s hc i)] with x hx
    exact ((clip_cont.comp hf).tendsto _).comp (speed_limit g s hc i hx.1 hx.2.1)
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop m a) 1
    (.of_forall fun _ => clip_bound _), ?_⟩
  have t := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ)) m
    (integrable_const _) (fun _ => .of_forall fun _ => clip_bound _) a
  refine t.congr fun j => ?_
  rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]

theorem lower_clip (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c) (i : ℕ) :
    IntegrableOn (fun x => clip (-velocity X D P d i x)) (Icc X.lo X.hi) ∧
    Tendsto (fun j => negativeLoss X i (c j)) atTop
      (𝓝 (∫ x in Icc X.lo X.hi, clip (-velocity X D P d i x))) :=
  on_clip g s hc i (ordered g).le (Subset.refl _) continuous_neg

end SlopeSelection
