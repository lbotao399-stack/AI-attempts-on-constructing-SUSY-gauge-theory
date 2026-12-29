import XuGap.PartitionIndex
import XuGap.VacuumLaw

/-! The mass in the original measure, with a joint auxiliary history.
The zero-mass specialization uses the undivided functional. -/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped ENNReal
namespace XuGap.PositiveHistory
set_option maxHeartbeats 800000

variable (r : ActualU1FiniteRegulator) {Ω : Type*} [MeasurableSpace Ω]
  (μ : Measure Ω) (links : Ω → r.gaugeConfig) (m : ℝ)

def historyWeight (ω : Ω) : ℝ := massWeight r m (links ω) / massZ r m

def sea : Measure Ω := μ.withDensity fun ω => ENNReal.ofReal (historyWeight r links m ω)

def density (k : ℕ) (f : Ω → Fin k → r.slots → ℂ) (ω : Ω) : ℂ :=
  (gaugeDensity r.beta (links ω) : ℂ) * fieldWord (links ω) m k (f ω) /
    denominator (n := r.geometry.n) r.beta m

omit [MeasurableSpace Ω] in
theorem history_nonnegative (hm : 0 < m) (ω : Ω) :
    0 ≤ historyWeight r links m ω :=
  div_nonneg (nonnegative_mass_weight r m hm _) (massZ_pos r m hm).le

theorem history_integral (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure r.geometry.n) (hm : 0 < m) :
    Integrable (historyWeight r links m) μ ∧
      (∫ ω, historyWeight r links m ω ∂μ) = 1 := by
  have hi : Integrable (massWeight r m) (Measure.map links μ) := by
    rw [hp]
    exact mass_integrable _ _
  have h : (∫ ω, massWeight r m (links ω) ∂μ) = massZ r m := by
    rw [← integral_map hl.aemeasurable hi.aestronglyMeasurable,hp,← massZ_eq]
  refine ⟨(hi.comp_measurable hl).div_const _,?_⟩
  unfold historyWeight
  rw [integral_div,h,div_self (massZ_pos r m hm).ne']

theorem sea_probability (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure r.geometry.n) (hm : 0 < m) :
    IsProbabilityMeasure (sea r μ links m) := by
  obtain ⟨hi,he⟩ := history_integral r μ links m hl hp hm
  constructor
  rw [sea,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (history_nonnegative r links m hm)),
    he, ENNReal.ofReal_one]

omit [MeasurableSpace Ω] in
theorem weight_cast_history (ω : Ω) :
    (historyWeight r links m ω : ℂ) =
      (gaugeDensity r.beta (links ω) : ℂ) * vacuum (links ω) m /
      denominator (n := r.geometry.n) r.beta m := by
  rw [historyWeight, Complex.ofReal_div, mass_cast, massZ_cast]

omit [MeasurableSpace Ω] in
theorem density_empty (ω : Ω) :
    density r links m 0 (fun _ j => Fin.elim0 j) ω =
      (historyWeight r links m ω : ℂ) := by
  rw [density,fieldWord_empty,weight_cast_history]

theorem sea_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hl : Measurable links) (hm : 0 < m) (F : Ω → E) :
    (∫ ω, F ω ∂sea r μ links m) =
      ∫ ω, historyWeight r links m ω • F ω ∂μ := by
  have h : Measurable (historyWeight r links m) :=
    ((mass_weight_continuous r m).measurable.comp hl).div_const _
  rw [sea,integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) F]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
    dsimp only
    rw [ENNReal.toReal_ofReal (history_nonnegative r links m hm ω)])

omit [MeasurableSpace Ω] in
theorem density_ratio (hm : 0 < m) (k : ℕ)
    (f : Ω → Fin k → r.slots → ℂ) (ω : Ω) :
    density r links m k f ω = (historyWeight r links m ω : ℂ) *
      (fieldWord (links ω) m k (f ω) / vacuum (links ω) m) := by
  rw [weight_cast_history,density]
  by_cases h : gaugeDensity r.beta (links ω) = 0
  · simp [h]
  have hn := vacuum_nonzero r.beta (links ω) m r.geometry.even h hm
  have hz : denominator (n := r.geometry.n) r.beta m ≠ 0 := by
    rw [← massZ_cast r]
    exact_mod_cast (massZ_pos r m hm).ne'
  field_simp
  ring

/-- Every ordered degree uses one copy of the physical sea measure. -/
theorem original_history (hl : Measurable links) (hm : 0 < m)
    (k : ℕ) (f : Ω → Fin k → r.slots → ℂ) :
    (∫ ω, density r links m k f ω ∂μ) =
    ∫ ω, fieldWord (links ω) m k (f ω) / vacuum (links ω) m ∂sea r μ links m := by
  rw [sea_integral r μ links m hl hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Complex.real_smul,density_ratio r links m hm]

theorem unfiltered_pullback (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure r.geometry.n)
    (q : ActualU1FiniteSourceRequest r)
    (hq : AEStronglyMeasurable
      (fun U => (gaugeDensity r.beta U:ℂ) * fieldWord U m q.degree (q.rows U))
        (linkMeasure r.geometry.n)) :
    (∫ ω, density r links m q.degree (q.rows ∘ links) ω ∂μ) =
      expectation r.beta m q.degree q.rows := by
  have h := hq
  rw [← hp] at h
  unfold density expectation numerator
  rw [integral_div,← hp,integral_map hl.aemeasurable h]
  rfl

/-- At m=0 we never divide on the draw, including on singular strata. -/
theorem original_zero (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure r.geometry.n)
    (q : ActualU1FiniteSourceRequest r)
    (hq : AEStronglyMeasurable
      (fun U => (gaugeDensity r.beta U:ℂ) * fieldWord U masslessTuning q.degree (q.rows U))
        (linkMeasure r.geometry.n)) :
    (∫ ω, density r links masslessTuning q.degree (q.rows ∘ links) ω ∂μ) =
      actualU1SourceFunctional r q :=
  unfiltered_pullback r μ links masslessTuning hl hp q hq

#print axioms XuGap.PositiveHistory.history_nonnegative
#print axioms XuGap.PositiveHistory.history_integral
#print axioms XuGap.PositiveHistory.sea_probability
#print axioms XuGap.PositiveHistory.weight_cast_history
#print axioms XuGap.PositiveHistory.density_empty
#print axioms XuGap.PositiveHistory.sea_integral
#print axioms XuGap.PositiveHistory.density_ratio
#print axioms XuGap.PositiveHistory.original_history
#print axioms XuGap.PositiveHistory.unfiltered_pullback
#print axioms XuGap.PositiveHistory.original_zero

end XuGap.PositiveHistory
