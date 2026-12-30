import XuGap.WardDefectCount
import XuGap.WardDefectCompareLaw

/-!
# Exact low-count moments on original positive draws

The continuous majorana extension is used only for measurability.
The function in the integral uses the original ordered kernel.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.Measured.Sea
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardGram (kernel)
namespace XuGap.WardDefect

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) (d k : ℕ) {h : ℝ}

def portion (u : ℝ) := if d ≤ u then u^k else 0

theorem portion_measurable : Measurable (portion d k) :=
  Measurable.ite measurableSet_Ici (measurable_id.pow_const _) measurable_const

theorem portion_bound {u L : ℝ} (hu : 0 ≤ u) (hl : u ≤ L) :
    0 ≤ portion d k u ∧ portion d k u ≤ L^k := by
  unfold portion
  split
  · exact ⟨pow_nonneg hu _,pow_le_pow_left₀ hu hl _⟩
  · exact ⟨le_rfl,pow_nonneg (hu.trans hl) _⟩

def counted (h : ℝ) (U : r.gaugeConfig) := portion d k (population (kernel U m) h)

theorem counted_nn (U : r.gaugeConfig) (h : ℝ) : 0 ≤ counted r m d k h U :=
  (portion_bound d k (population_bounds _ _).1 (population_bounds _ _).2).1

theorem counted_integrable (hm : 0 < m) (hh : 0 < h) :
    Integrable (counted r m d k h) (law r m) := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  let n := r.geometry.n
  let A := fun U : Config n => orderedMatrix (majoranaExtension U m)
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    change Continuous fun U : Config n =>
      majoranaExtension U m ((slotOrder n).symm i) ((slotOrder n).symm j)
    exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))
  have hf := (portion_measurable d k).comp (population_measurable hA hh)
  have hi : Integrable (fun U => portion d k (population (A U) h)) (law r m) := by
    apply (integrable_const (μ := law r m) ((Fintype.card (Fin (slotCount n)):ℝ)^k)).mono'
      hf.aestronglyMeasurable
    refine Filter.Eventually.of_forall ?_
    intro U
    obtain ⟨hn,hu⟩ := population_bounds (A U) h
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (portion_bound d k hn hu).1]
    exact (portion_bound d k hn hu).2
  refine hi.congr ?_
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  simp only [A,n,counted,kernel,majoranaExtension_eq_actual r.beta m U
    (actual_slack_admitted r.beta U hu)]

#print axioms XuGap.WardDefect.portion
#print axioms XuGap.WardDefect.portion_measurable
#print axioms XuGap.WardDefect.portion_bound
#print axioms XuGap.WardDefect.counted
#print axioms XuGap.WardDefect.counted_nn
#print axioms XuGap.WardDefect.counted_integrable

end XuGap.WardDefect
