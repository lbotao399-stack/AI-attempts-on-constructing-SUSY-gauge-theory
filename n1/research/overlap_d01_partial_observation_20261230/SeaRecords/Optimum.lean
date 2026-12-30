import SeaRecords.Pairing

/-! The maximum for a sub-sigma-algebra is achieved by one measurable phase. -/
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

def visible (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) : ℝ :=
  ∫ x, ‖mean μ m z x‖ ∂μ

def choosePhase (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) (x : X) : ℂ :=
  phase (mean μ m z x)

theorem phase_meas (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) :
    Measurable[m] (choosePhase μ m z) :=
  measurable_phase.comp (mean_meas μ m z)

theorem phase_unit (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) (x : X) :
    ‖choosePhase μ m z x‖ = 1 := phase_norm _

theorem visible_nonneg (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) :
    0 ≤ visible μ m z := integral_nonneg fun _ => norm_nonneg _

theorem attain [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ) :
    (∫ x, choosePhase μ m z x * z x ∂μ) = (visible μ m z : ℂ) := by
  rw [mean_pairing hm (phase_meas μ m z) (fun x => (phase_unit μ m z x).le) hz]
  simp_rw [choosePhase,phase_read]
  exact integral_complex_ofReal

theorem upper [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hq : Measurable[m] q) (hb : ∀ x, ‖q x‖ ≤ 1) :
    ‖∫ x, q x * z x ∂μ‖ ≤ visible μ m z := by
  rw [mean_pairing hm hq hb hz]
  refine norm_integral_le_of_norm_le (mean_int μ m z).norm ?_
  exact Filter.Eventually.of_forall fun x => by
    simpa [norm_mul] using mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (mean μ m z x))

theorem improves_on_refinement [IsFiniteMeasure μ] {l : MeasurableSpace X}
    (hm : l ≤ m₀) (hl : m ≤ l) (hz : Integrable z μ) :
    visible μ m z ≤ visible μ l z := by
  have h := upper hm hz ((phase_meas μ m z).mono hl le_rfl)
    (fun x => (phase_unit μ m z x).le)
  rwa [attain (hl.trans hm) hz,Complex.norm_real,Real.norm_of_nonneg (visible_nonneg μ m z)] at h

#print axioms XuGap.SeaRecords.visible
#print axioms XuGap.SeaRecords.choosePhase
#print axioms XuGap.SeaRecords.phase_meas
#print axioms XuGap.SeaRecords.phase_unit
#print axioms XuGap.SeaRecords.visible_nonneg
#print axioms XuGap.SeaRecords.attain
#print axioms XuGap.SeaRecords.upper
#print axioms XuGap.SeaRecords.improves_on_refinement

end XuGap.SeaRecords
