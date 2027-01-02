import MinorField
import Paper.Variation

/-! # Absolute moments under a finite gauge law on the regular set -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} {k : ℕ} (cut : Lattice N)
variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem amplitude_integrable {O : GaugeField (N*2) → Grassmann N} (hO : Tame O) :
    Integrable (fun U => amplitude cut (fermionLinks U) (O U)) μ := by
  have g := tame_gaussian (masked_entry (form_continuous cut))
  obtain ⟨a,C,b⟩ := (g.mul hO) berezinOn
  refine ((Integrable.of_bound a.aestronglyMeasurable C (ae_of_all μ b)).div_const
    (massIntegral N)).congr ?_
  filter_upwards [h] with U hu
  rw [masked_eq _ hu]
  exact (div_eq_iff mass_ne).mpr (physical_reading cut _ hu (O U)).symm

theorem gluino_mass_integrable (m : ℝ) :
    Integrable (fun U => gluinoIntegral cut (fermionLinks U) m 0) μ := by
  have hc : ContinuousOn (fun U : GaugeField (N*2) =>
      gluinoIntegral cut (fermionLinks U) m 0) {U | Regular (fermionLinks U)} :=
    (integral_continuous cut m 0).comp links_continuous.continuousOn fun _ hU => hU
  have hi := hc.integrableOn_compact (μ:=μ) (regular_closed.preimage links_continuous).isCompact
  have hμ : μ.restrict (fermionLinks ⁻¹' {U | Regular U}) = μ :=
    Measure.restrict_eq_self_of_ae_mem h
  rwa [IntegrableOn,hμ] at hi

def massPartition (μ : Measure (GaugeField (N*2))) (m : ℝ) :=
  ∫ U, ‖gluinoIntegral cut (fermionLinks U) m 0‖ ∂μ

omit [IsFiniteMeasure μ] in
theorem mass_partition_value {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    (massPartition cut μ m : ℂ) = ∫ U, gluinoIntegral cut (fermionLinks U) m 0 ∂μ := by
  rw [massPartition,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [h] with U hu
  symm
  apply Complex.eq_coe_norm_of_nonneg
  rcases hm.eq_or_lt with e | p
  · rw [← e]
    exact gluino_nonneg cut _ hu
  exact (gluino_pos cut _ hu p hm1).le

theorem mass_moment {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    (∫ U, ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ∂μ) ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        massPartition cut μ m := by
  rw [massPartition,← integral_const_mul]
  apply integral_mono_ae (amplitude_integrable cut h (column_tame x l Z)).norm
    ((gluino_mass_integrable cut h m).norm.const_mul _)
  filter_upwards [h] with U hu
  exact mass_column cut U hu hm hm1 x l Z

end
end Paper.Occupied
