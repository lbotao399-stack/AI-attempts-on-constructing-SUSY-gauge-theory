import TargetReconstruction.Energy.Real.Speed
import TargetReconstruction.Energy.Real.Transfer
import TargetReconstruction.Energy.Slope.Bounded
import TargetReconstruction.Energy.Slope.Cost

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Bounded.lean` (#2558, Guo Shaoyang).

 Bounded convergence uses the speed in the real parameter. The secants need no joint measurability. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P : ℕ → ℕ → ℂ → ℂ}

theorem real_on_clip (g : RealData X) (s : PairLimit X c D P) (hc : StrictMono c)
    (i : ℕ) {l r : ℝ} (h : l ≤ r) (sub : Icc l r ⊆ Icc X.lo X.hi)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => clip (f (velocity X D P 1 i x))) (Icc l r) ∧
    Tendsto (fun j => ∫ x in l..r, clip (f (speed X i (c j) x))) atTop
      (𝓝 (∫ x in Icc l r, clip (f (velocity X D P 1 i x)))) := by
  have m (j : ℕ) : AEStronglyMeasurable (fun x => clip (f (speed X i (c j) x)))
      (volume.restrict (Icc l r)) :=
    ((clip_cont.comp hf).comp_continuousOn ((real_speed_cont g i (c j)).mono sub)).aestronglyMeasurable
      measurableSet_Icc
  have a : ∀ᵐ x ∂volume.restrict (Icc l r), Tendsto
      (fun j => clip (f (speed X i (c j) x))) atTop (𝓝 (clip (f (velocity X D P 1 i x)))) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (seen_ae g s hc i)] with x hx
    exact ((clip_cont.comp hf).tendsto _).comp (real_speed_limit g hc i hx.1 hx.2)
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop m a) 1
    (.of_forall fun _ => clip_bound _), ?_⟩
  have t := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ)) m
    (integrable_const _) (fun _ => .of_forall fun _ => clip_bound _) a
  refine t.congr fun j => ?_
  rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]

theorem real_lower_clip (g : RealData X) (s : PairLimit X c D P) (hc : StrictMono c) (i : ℕ) :
    IntegrableOn (fun x => clip (-velocity X D P 1 i x)) (Icc X.lo X.hi) ∧
    Tendsto (fun j => negativeLoss X i (c j)) atTop
      (𝓝 (∫ x in Icc X.lo X.hi, clip (-velocity X D P 1 i x))) :=
  real_on_clip g s hc i (real_ordered g).le (Subset.refl _) continuous_neg

theorem real_expense (g : RealData X) (s : PairLimit X c D P)
    {θ : ℝ} {C : ℝ≥0∞} (hc : C ≠ ∞) (h : real_Rare X θ C) (i : ℕ) :
    IntegrableOn (fun x => Real.exp (θ * deficit X D i x)) (Icc X.lo X.hi) ∧
    (∫ x in Icc X.lo X.hi, Real.exp (θ * deficit X D i x)) ≤ C.toReal := by
  have m : AEStronglyMeasurable (fun x => Real.exp (θ * deficit X D i x))
      (volume.restrict (Icc X.lo X.hi)) :=
    (aemeasurable_const.mul (real_deficit_meas g s i)).exp.aestronglyMeasurable
  have p : 0 ≤ᶠ[ae (volume.restrict (Icc X.lo X.hi))]
      (fun x => Real.exp (θ * deficit X D i x)) := .of_forall fun _ => (Real.exp_pos _).le
  refine ⟨⟨m,(hasFiniteIntegral_iff_ofReal p).2 ((h s i).trans_lt hc.lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae p m]
  exact ENNReal.toReal_mono hc (h s i)

end RealSlopes
