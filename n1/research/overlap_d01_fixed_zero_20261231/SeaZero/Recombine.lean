import SeaZero.Combination

/-! Use nonnegativity on every Borel set to cancel the negative part, before testing. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
variable {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
  (μ : ι → Measure X) (d : ι → ℝ) [∀ i, IsFiniteMeasure (μ i)]
open scoped ENNReal

theorem disk_integrable {ν : Measure X} [IsFiniteMeasure ν] {v : X → ℂ}
    (hv : Measurable v) (bv : ∀ x, ‖v x‖ ≤ 1) : Integrable v ν :=
  (integrable_const (μ:=ν) (1:ℝ)).mono' hv.aestronglyMeasurable
    (Filter.Eventually.of_forall bv)

theorem indicator_value (ν : Measure X) {E : Set X} (he : MeasurableSet E) :
    (∫ x, E.indicator (fun _ => (1:ℂ)) x ∂ν) = (ν.real E : ℂ) := by
  rw [integral_indicator he,setIntegral_const,Complex.real_smul,mul_one]

theorem part_le_of_events
    (h : ∀ E : Set X, MeasurableSet E → 0 ≤ ∑ i, d i * (μ i).real E) :
    part μ (-d) ≤ part μ d := by
  haveI := part_finite μ d
  haveI := part_finite μ (-d)
  refine Measure.le_iff.mpr fun E he => ?_
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have b : ∀ x, ‖E.indicator (fun _ => (1:ℂ)) x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ E <;> simp [hx]
  have t := difference_value μ d (measurable_const.indicator he) b
  simp_rw [indicator_value _ he,← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_sub] at t
  exact sub_nonneg.mp ((Complex.ofReal_injective t).symm ▸ (h E he))

theorem recombine_value (h : part μ (-d) ≤ part μ d)
    {v : X → ℂ} (hv : Measurable v) (bv : ∀ x, ‖v x‖ ≤ 1) :
    (∫ x, v x ∂recombine μ d) = ∑ i, (d i : ℂ) * ∫ x, v x ∂μ i := by
  haveI := part_finite μ (-d)
  haveI := recombine_finite μ d
  have hh : recombine μ d + part μ (-d) = part μ d := Measure.sub_add_cancel_of_le h
  rw [← difference_value μ d hv bv,← hh,
    integral_add_measure (disk_integrable hv bv) (disk_integrable hv bv),add_sub_cancel_right]

#print axioms XuGap.SeaZero.disk_integrable
#print axioms XuGap.SeaZero.indicator_value
#print axioms XuGap.SeaZero.part_le_of_events
#print axioms XuGap.SeaZero.recombine_value

end XuGap.SeaZero
