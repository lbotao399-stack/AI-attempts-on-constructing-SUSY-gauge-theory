import SeaRecords.Optimum

/-! Testing the exceptional record gives the pointwise contraction, independently of any disintegration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : @Measure X m₀}
variable {q z : X → ℂ}

theorem restricted_mean [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hu : ∀ x, ‖z x‖ = 1) {D : Set X} (hD : MeasurableSet[m] D) :
    ∫ x in D, ‖mean μ m z x‖ ∂μ ≤ ∫ _ in D, (1:ℝ) ∂μ := by
  let q := D.indicator (choosePhase μ m z)
  have hq : Measurable[m] q := (phase_meas μ m z).indicator hD
  have hb : ∀ x, ‖q x‖ ≤ 1 := fun x => by
    by_cases h : x ∈ D <;> simp [q,h,phase_unit]
  have e : (∫ x, q x * z x ∂μ) = (∫ x in D, ‖mean μ m z x‖ ∂μ : ℝ) := by
    rw [mean_pairing hm hq hb hz, ← integral_complex_ofReal,
      ← integral_indicator (hm _ hD)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases h : x ∈ D <;> simp [q,h,choosePhase,phase_read]
  have bound : ‖∫ x, q x * z x ∂μ‖ ≤ ∫ x, D.indicator (fun _ => (1:ℝ)) x ∂μ := by
    refine norm_integral_le_of_norm_le ((integrable_const _).indicator (hm _ hD)) ?_
    exact Filter.Eventually.of_forall fun x => by
      by_cases h : x ∈ D <;> simp [q,h,norm_mul,phase_unit,hu]
  rw [e,Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at bound
  rwa [integral_indicator (hm _ hD)] at bound

theorem mean_disk [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hu : ∀ x, ‖z x‖ = 1) : ∀ᵐ x ∂μ, ‖mean μ m z x‖ ≤ 1 := by
  let D := {x | 1 < ‖mean μ m z x‖}
  have hD : MeasurableSet[m] D := (mean_meas μ m z)
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hi : Integrable (fun x => ‖mean μ m z x‖ - 1) (μ.restrict D) :=
    ((mean_int μ m z).norm.sub (integrable_const 1)).restrict
  have hn : 0 ≤ᵐ[μ.restrict D] (fun x => ‖mean μ m z x‖ - 1) := by
    filter_upwards [ae_restrict_mem (hm _ hD)] with x hx using sub_nonneg.mpr (le_of_lt hx)
  have hz' : ∫ x in D, ‖mean μ m z x‖ - 1 ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_sub (mean_int μ m z).norm.restrict (integrable_const 1)]
    exact sub_nonpos.mpr (restricted_mean hm hz hu hD)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz'
  have ha : ∀ᵐ x ∂μ, x ∈ D → ‖mean μ m z x‖ - 1 = 0 :=
    (ae_restrict_iff' (hm _ hD)).mp he
  filter_upwards [ha] with x hx
  exact le_of_not_gt fun h => (sub_pos.mpr h).ne' (hx h)

#print axioms XuGap.SeaRecords.restricted_mean
#print axioms XuGap.SeaRecords.mean_disk

end XuGap.SeaRecords
