import SeaEndpoints
import SeaHistory
import XuGap.ActualU1ResidualStageDec30

/-! The positive-sea identity for the actual U1 residual stage. Every
unfiltered continuous request has the stated honest integral. The zero
reference stays in the undivided formulation. -/

noncomputable section
open MeasureTheory Finset XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped ENNReal Matrix
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1200000

variable (s : ActualU1ResidualStage) {Ω : Type*} [MeasurableSpace Ω]
  (μ : Measure Ω) (links : Ω → s.reference.gaugeConfig)

theorem stage_partition : 0 < s.Z.re ∧ s.Z.im = 0 := by
  constructor
  · rcases (residual_mass_nonneg s).eq_or_lt with h|h
    · rw [ActualU1ResidualStage.Z, ← h]
      exact actual_partition_pos s.reference
    · exact massZ_pos s.reference s.mass h
  · rw [ActualU1ResidualStage.Z, ← massZ_cast s.reference,Complex.ofReal_im]

theorem stage_normalized : s.read 0 (fun _ j => Fin.elim0 j) = 1 := by
  refine residual_empty_read s (fun h => ?_)
  have hh := (stage_partition s).1
  simp [h] at hh

theorem stage_probability (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure s.reference.geometry.n) (hr : 0 < s.rho) :
    IsProbabilityMeasure (sea s.reference μ links s.mass) :=
  sea_probability _ _ _ _ hl hp (residual_mass_pos s hr)

theorem stage_admitted (hl : Measurable links) :
    ∀ᵐ ω ∂sea s.reference μ links s.mass, gaugeDensity s.reference.beta (links ω) ≠ 0 := by
  have h : Measurable (historyWeight s.reference links s.mass) :=
    ((mass_weight_continuous _ _).measurable.comp hl).div_const _
  rw [sea,ae_withDensity_iff h.ennreal_ofReal]
  refine Filter.Eventually.of_forall fun ω hw hz => hw ?_
  simp [historyWeight,massWeight,hz]

theorem stage_request (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure s.reference.geometry.n)
    (k : ℕ) (f : s.reference.gaugeConfig → Fin k → s.reference.slots → ℂ)
    (hf : Continuous f) :
    Integrable (density s.reference links s.mass k (f ∘ links)) μ ∧
    (∫ ω, density s.reference links s.mass k (f ∘ links) ω ∂μ) = s.read k f := by
  have h := residual_source_integrable s k f hf
  refine ⟨?_,unfiltered_pullback _ _ _ _ hl hp ⟨k,f⟩ h.aestronglyMeasurable⟩
  rw [← hp] at h
  exact (h.comp_measurable hl).div_const _

def signedBin (d : ℕ) (z : Ω → Fin (2*d) → s.reference.slots → ℂ)
    (p : Plan d) (ω : Ω) (i : Fin d) (c : ℝ) : ℂ :=
  entries d p id (fun v u => binPair (links ω) s.mass c (z ω v) (z ω u)) i

def spectralWord (d : ℕ) (z : Ω → Fin (2*d) → s.reference.slots → ℂ) (ω : Ω) : ℂ :=
  ∑ p ∈ plans d, ∑ h ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
    ∏ i, signedBin s links d z p ω i (h i)

omit [MeasurableSpace Ω] in
theorem spectral_density (hr : 0 < s.rho)
    (d : ℕ) (z : Ω → Fin (2*d) → s.reference.slots → ℂ) (ω : Ω) :
    density s.reference links s.mass (2*d) z ω =
      historyWeight s.reference links s.mass ω • spectralWord s links d z ω := by
  rw [density,Complex.real_smul,weight_cast_history]
  by_cases h : gaugeDensity s.reference.beta (links ω) = 0
  · simp [h]
  rw [native_assignments s.reference.beta s.mass (links ω) h (residual_mass_pos s hr)]
  unfold spectralWord signedBin
  ring

theorem stage_spectral (hl : Measurable links) (hr : 0 < s.rho)
    (d : ℕ) (z : Ω → Fin (2*d) → s.reference.slots → ℂ)
    (hz : Integrable (density s.reference links s.mass (2*d) z) μ) :
    Integrable (spectralWord s links d z) (sea s.reference μ links s.mass) ∧
    (∫ ω, spectralWord s links d z ω ∂sea s.reference μ links s.mass) =
    ∫ ω, density s.reference links s.mass (2*d) z ω ∂μ := by
  have h : Measurable (historyWeight s.reference links s.mass) :=
    ((mass_weight_continuous _ _).measurable.comp hl).div_const _
  have hn := history_nonnegative s.reference links s.mass (residual_mass_pos s hr)
  constructor
  · rw [sea,integrable_withDensity_iff_integrable_smul' h.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [ENNReal.toReal_ofReal (hn _), ← spectral_density s links hr]
    exact hz
  · rw [sea_integral _ _ _ _ hl (residual_mass_pos s hr)]
    simp_rw [← spectral_density s links hr]

theorem stage_exact (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure s.reference.geometry.n) (hr : 0 < s.rho)
    (d : ℕ) (f : s.reference.gaugeConfig → Fin (2*d) → s.reference.slots → ℂ)
    (hf : Continuous f) :
    Integrable (spectralWord s links d (f ∘ links)) (sea s.reference μ links s.mass) ∧
    (∫ ω, spectralWord s links d (f ∘ links) ω ∂sea s.reference μ links s.mass) =
      s.read (2*d) f := by
  obtain ⟨hi,he⟩ := stage_request s μ links hl hp (2*d) f hf
  obtain ⟨hj,hh⟩ := stage_spectral s μ links hl hr d (f ∘ links) hi
  exact ⟨hj,hh.trans he⟩

theorem zero_saturation (r : ActualU1FiniteRegulator)
    (l : Ω → r.gaugeConfig) (hl : Measurable l)
    (hp : Measure.map l μ = linkMeasure r.geometry.n)
    (q : ActualU1FiniteSourceRequest r) (hf : Continuous q.rows) :
    Integrable (density r l masslessTuning q.degree (q.rows ∘ l)) μ ∧
    (∫ ω, density r l masslessTuning q.degree (q.rows ∘ l) ω ∂μ) =
      actualU1SourceFunctional r q := by
  have h := stage_request (ActualU1ResidualStage.zeroRef r) μ l hl hp q.degree q.rows hf
  rw [residual_zero_read] at h
  simpa only [ActualU1ResidualStage.mass, ActualU1ResidualStage.zeroRef,
    mul_zero, masslessTuning,actualU1_finite_source_literal] using h

#print axioms XuGap.PositiveHistory.stage_partition
#print axioms XuGap.PositiveHistory.stage_normalized
#print axioms XuGap.PositiveHistory.stage_probability
#print axioms XuGap.PositiveHistory.stage_admitted
#print axioms XuGap.PositiveHistory.stage_request
#print axioms XuGap.PositiveHistory.spectral_density
#print axioms XuGap.PositiveHistory.stage_spectral
#print axioms XuGap.PositiveHistory.stage_exact
#print axioms XuGap.PositiveHistory.zero_saturation

end XuGap.PositiveHistory
