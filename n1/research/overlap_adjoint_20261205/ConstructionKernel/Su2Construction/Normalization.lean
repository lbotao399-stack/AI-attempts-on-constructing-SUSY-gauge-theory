import Su2Construction.Coefficient
import XuGap.FiniteMeasure

/-! One orientation and one denominator for every real nonnegative mass,
including the singular endpoint. No selection of a component of gauge space. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

variable (r : FixedRegulator) (m : ℝ)

theorem oriented (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
    Skew (orderedMatrix (majoranaMatrix U m)) ∧
    vacuum U 1 = 1 ∧
    Continuous (vacuum U) ∧
    (∀ t, conj (vacuum U t) = vacuum U t) ∧
    (∀ t, 0 < t → 0 < (vacuum U t).re) ∧
    (∀ t, 0 ≤ t → 0 ≤ (vacuum U t).re) ∧
    (∀ t, vacuum U (-t) = vacuum U t * Complex.I ^ modeCount r U) :=
  ⟨skew_majorana r.beta U m ha, unit_mass_vacuum r.geometry.even U,
    vacuum_continuous U,fun t => vacuum_real r.beta U t r.geometry.even ha,
    vacuum_positive r.beta U r.geometry.even ha, vacuum_nonnegative r.beta U r.geometry.even ha,
    mass_change_vacuum r U ha⟩

theorem positive_partition (hm : 0 ≤ m) : 0 < massZ r m := by
  rcases hm.eq_or_lt with e | e
  · subst m
    exact actual_partition_pos r
  · exact massZ_pos r m e

theorem denominator_ne (hm : 0 ≤ m) :
    denominator (n := r.geometry.n) r.beta m ≠ 0 := by
  rw [← massZ_cast r m]
  exact Complex.ofReal_ne_zero.mpr (positive_partition r m hm).ne'

theorem partition_law (hm : 0 ≤ m) :
    Integrable (fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) * vacuum U m)
      (linkMeasure r.geometry.n) ∧
    (denominator (n := r.geometry.n) r.beta m).im = 0 ∧
    0 < (denominator (n := r.geometry.n) r.beta m).re ∧
    expectation (n := r.geometry.n) r.beta m 0 (fun _ j => Fin.elim0 j) = 1 := by
  refine ⟨?_, ?_, positive_partition r m hm,
    expectation_empty _ _ (denominator_ne r m hm)⟩
  · letI := links_probability r.geometry.n
    exact (actual_weighted_residual_vacuum_continuous r.beta m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · rw [← massZ_cast r m,Complex.ofReal_im]

theorem density_continuous {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
    (hf : Covered r f) :
    Continuous (fun U => (gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U)) := by
  obtain ⟨F,hF,h⟩ := hf
  refine (actual_weighted_word_continuous r.beta m k F hF
    (actual_slack_admitted r.beta)).congr ?_
  intro U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [ha]
  · rw [h U ha]

theorem coefficient_integrable {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
    (hf : Covered r f) :
    Integrable (fun U => (gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U))
      (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact (density_continuous r m hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem coefficient_normalized (hm : 0 ≤ m) (k : ℕ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) (hf : Covered r f) :
    Integrable (fun U => (gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U) /
        denominator (n := r.geometry.n) r.beta m) (linkMeasure r.geometry.n) ∧
    expectation r.beta m k f * denominator (n := r.geometry.n) r.beta m =
      numerator r.beta m k f ∧
    expectation r.beta m k f =
      ∫ U, (gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U) /
        denominator (n := r.geometry.n) r.beta m ∂linkMeasure r.geometry.n := by
  refine ⟨(coefficient_integrable r m hf).div_const _,
    div_mul_cancel₀ _ (denominator_ne r m hm), ?_⟩
  rw [integral_div]
  rfl

theorem mass_continuity {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
    (hf : Covered r f) :
    Continuous (fun t => numerator r.beta t k f) ∧
    Continuous (fun t => denominator (n := r.geometry.n) r.beta t) ∧
    ContinuousOn (fun t => expectation r.beta t k f) (Set.Ici 0) := by
  obtain ⟨F,hF,h⟩ := hf
  have hx : Continuous (fun t => numerator r.beta t k f) := by
    have a : Continuous (fun t => numerator r.beta t k F) :=
      varying_numerator continuous_const continuous_id k (f := fun _ => F) (hF.comp continuous_snd)
    refine a.congr ?_
    intro t
    apply integral_congr_ae
    filter_upwards with U
    by_cases ha : gaugeDensity r.beta U = 0
    · simp [ha]
    · rw [h U ha]
  have hy : Continuous (fun t => denominator (n := r.geometry.n) r.beta t) :=
    varying_denominator _ continuous_const continuous_id
  exact ⟨hx,hy,hx.continuousOn.div hy.continuousOn (fun t ht => denominator_ne r t ht)⟩

theorem positive_to_zero {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
    (hf : Covered r f) :
    Tendsto (fun t => expectation r.beta t k f) (𝓝[>] 0)
      (𝓝 (r.originalExpectation k f)) := by
  have h := (mass_continuity r hf).2.2 0 (Set.left_mem_Ici : (0:ℝ) ∈ Set.Ici 0)
  exact h.mono Set.Ioi_subset_Ici_self

theorem residual_bound (s : ActualU1ResidualStage) :
    0 < s.Z.re ∧ s.Z.im = 0 ∧ s.Z ≠ 0 ∧
    s.read 0 (fun _ j => Fin.elim0 j) = 1 ∧ s.mass / s.reference.spacing = s.rho := by
  have h := partition_law s.reference s.mass (residual_mass_nonneg s)
  exact ⟨h.2.2.1,h.2.1,denominator_ne _ _ (residual_mass_nonneg s),h.2.2.2,
    residual_physical_mass s⟩

end XuGap.Su2Construction
end
