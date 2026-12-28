import XuGap.TuplePartition

/-!
# The original probability measure

Only the massless vacuum has a probability interpretation here.
Its null sets cannot be discarded in the undivided source integral.
-/

noncomputable section
open MeasureTheory Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

def actualU1Density (r : ActualU1FiniteRegulator) (V : r.gaugeConfig) : ℝ :=
  ActualFiniteSU2OverlapU01.gaugeDensity r.beta V * (vacuum V masslessTuning).re /
    (actualU1VacuumDenominator r).re

def actualU1Law (r : ActualU1FiniteRegulator) : Measure r.gaugeConfig :=
  (linkMeasure r.geometry.n).withDensity (fun V => ENNReal.ofReal (actualU1Density r V))

variable (r : ActualU1FiniteRegulator)

theorem actualU1Density_tuple (U : BoxGauge r.geometry.n) :
    actualU1Density r (tupleConfig r.geometry.n U) = normalizedVacuum r.beta U := by
  rw [actualU1Density,tupleConfig_density,actualU1_partition,Complex.ofReal_re,normalizedVacuum,
    vacuumDensity]
  by_cases h : XuGap.gaugeDensity r.beta U = 0
  · simp [h]
  rw [tupleConfig_vacuum U h,masslessTuning]

theorem actualU1Density_nonneg (V : r.gaugeConfig) : 0 ≤ actualU1Density r V := by
  obtain ⟨U,rfl⟩ := (tupleConfig_bijective r.geometry.n).2 V
  rw [actualU1Density_tuple]
  exact normalizedVacuum_nonneg r.geometry.even _ _

theorem actualU1Density_continuous : Continuous (actualU1Density r) := by
  rw [tuple_continuous_iff]
  simp only [actualU1Density_tuple]
  exact normalizedVacuum_continuous r.beta

theorem actualU1Law_tuple :
    MeasurePreserving (tupleConfig r.geometry.n)
      (vacuumLaw r.geometry.n r.beta) (actualU1Law r) := by
  have hc := (tupleConfig_continuous r.geometry.n).measurable
  refine ⟨hc,?_⟩
  ext s hs
  rw [Measure.map_apply hc hs,vacuumLaw,actualU1Law,
    withDensity_apply _ (hc hs),withDensity_apply _ hs]
  simpa only [actualU1Density_tuple] using
    (tupleConfig_haar r.geometry.n).setLIntegral_comp_preimage_emb
      (tupleConfig_embedding r.geometry.n) (fun V => ENNReal.ofReal (actualU1Density r V)) s

theorem actualU1Law_probability : IsProbabilityMeasure (actualU1Law r) := by
  haveI := vacuumLaw_probability r.geometry.even r.beta
  rw [← (actualU1Law_tuple r).map_eq]
  exact isProbabilityMeasure_map (actualU1Law_tuple r).measurable.aemeasurable

theorem actualU1Law_regular :
    ∀ᵐ V ∂actualU1Law r, ActualFiniteSU2OverlapU01.gaugeDensity r.beta V ≠ 0 ∧
      (r.actualD V).det ≠ 0 := by
  apply (ae_withDensity_iff (actualU1Density_continuous r).measurable.ennreal_ofReal).mpr
  refine Filter.Eventually.of_forall ?_
  intro V h
  have hg : ActualFiniteSU2OverlapU01.gaugeDensity r.beta V ≠ 0 := by
    intro he
    exact h (by simp [actualU1Density,he])
  obtain ⟨hr,_,hd,_⟩ := supported_vacuum r.geometry.even V hg
    (m := masslessTuning) ⟨le_rfl,zero_le_one⟩
  refine ⟨hg,?_⟩
  rw [FixedRegulator.actualD,← hd,← hr]
  apply pow_ne_zero
  apply Complex.ofReal_ne_zero.mpr
  intro he
  exact h (by simp [actualU1Density,he])

end XuGap

#print axioms XuGap.actualU1Density_tuple
#print axioms XuGap.actualU1Density_nonneg
#print axioms XuGap.actualU1Density_continuous
#print axioms XuGap.actualU1Law_tuple
#print axioms XuGap.actualU1Law_probability
#print axioms XuGap.actualU1Law_regular
