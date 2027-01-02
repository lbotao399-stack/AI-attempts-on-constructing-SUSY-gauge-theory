import Su2Construction.ExactFlux

/-! One flattened transformation per gauge configuration, simultaneous
in the probe, the mass, and the whole ordered source family. It need
not vary continuously. Its weighted coefficients do. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable (r : FixedRegulator)

theorem universal_quarter :
    ∃ T : r.gaugeConfig → Op r.geometry.n,
      (∀ U, T U ^ 4 = 1) ∧
      (∀ (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2) (U : r.gaugeConfig),
        U ∈ closure {V | backgroundWeight r.beta B V ≠ 0} →
        (T U).det = Complex.I ^ modeCount r U ∧
        (∀ m : ℝ, (T U)ᵀ * majoranaMatrix U m * T U = majoranaMatrix U (-m)) ∧
        (∀ (m : ℝ) (k : ℕ) (f : Fin k → r.slots → ℂ),
          fieldWord U (-m) k (fun j => f j ᵥ* T U) =
          fieldWord U m k f * Complex.I ^ modeCount r U)) ∧
      (∀ (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2)
        (m : ℝ) (k : ℕ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) (c : r.gaugeConfig → ℂ),
        backgroundSource r.beta (-m) B (fun U j => f U j ᵥ* T U) c =
          backgroundSource r.beta m B f (fun U => c U * Complex.I ^ modeCount r U) ∧
        (Continuous f → Continuous c →
          Continuous (fun U => c U * ((backgroundWeight r.beta B U : ℂ) *
            fieldWord U (-m) k (fun j => f U j ᵥ* T U))))) ∧
      (∀ (m : ℝ) (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)
        (S : Set r.gaugeConfig),
        measured r (-m) ⟨q.degree,fun U j => q.rows U j ᵥ* T U⟩ c S = measured r m q c S) := by
  have e (U : r.gaugeConfig) : ∃ T : Op r.geometry.n, T^4 = 1 ∧
      ∀ B, U ∈ closure {V | backgroundWeight r.beta B V ≠ 0} →
        T.det = Complex.I ^ modeCount r U ∧
          ∀ m, Tᵀ * majoranaMatrix U m * T = majoranaMatrix U (-m) := by
    by_cases h : ∃ B, U ∈ closure {V | backgroundWeight r.beta B V ≠ 0}
    · obtain ⟨B,h⟩ := h
      obtain ⟨T,hT,hd,hm⟩ := bg_mass_change r U h
      exact ⟨T,hT,fun _ _ => ⟨hd,hm⟩⟩
    exact ⟨1,one_pow _,fun B hb => (h ⟨B,hb⟩).elim⟩
  choose T hT h using e
  have he (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2) (U : r.gaugeConfig)
      (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0})
      (m : ℝ) (k : ℕ) (f : Fin k → r.slots → ℂ) :
      fieldWord U (-m) k (fun j => f j ᵥ* T U) = fieldWord U m k f * Complex.I ^ modeCount r U := by
    have hw := source_congruence _ (T U) (bg_skew_majorana r.beta U m ha) f
    rw [(h U B ha).2,(h U B ha).1] at hw
    exact hw
  refine ⟨T,hT,fun B U ha => ⟨(h U B ha).1,(h U B ha).2,he B U ha⟩,?_,?_⟩
  · intro B m k f c
    have hw (U : r.gaugeConfig) : (backgroundWeight r.beta B U : ℂ) *
        fieldWord U (-m) k (fun j => f U j ᵥ* T U) =
        (backgroundWeight r.beta B U : ℂ) * fieldWord U m k (f U) * Complex.I ^ modeCount r U := by
      by_cases ha : backgroundWeight r.beta B U = 0
      · simp [ha]
      rw [he B U (subset_closure ha),mul_assoc]
    constructor
    · unfold backgroundSource
      apply integral_congr_ae
      filter_upwards with U
      rw [hw]
      ring
    · intro hf hc
      simp_rw [hw]
      exact hc.mul (phase_continuous r B m f hf)
  · intro m q c S
    unfold measured
    apply integral_congr_ae
    filter_upwards with U
    by_cases ha : gaugeDensity r.beta U = 0
    · simp [coefficient,ha]
    have hz : backgroundWeight r.beta 0 U ≠ 0 := by rwa [zero_weight]
    simp only [coefficient,he 0 U (subset_closure hz),physical_sign r U ha,
      mul_one,physical_even_partition]

end XuGap.Su2Construction
end
