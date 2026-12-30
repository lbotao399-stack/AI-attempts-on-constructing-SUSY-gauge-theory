import SeaRatio.Excess

/-! Uniform one-sided domination of the normalized height readings. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
open SeaZero
variable (r : FixedRegulator) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
include hx h hy

theorem reading_control :
    Control (readings r x) (readings r y) (increment r x y) ceiling := by
  haveI := readings_finite r x
  haveI := readings_finite r y
  obtain ⟨lo,hi⟩ := fraction_range r hx h hy
  refine ⟨lo,hi.le,event_ceiling r hx (h.trans hy) MeasurableSet.univ,?_,?_⟩
  · haveI := scaled_finite (readings r x) (1 - increment r x y)
    refine Measure.le_iff.mpr fun E he => ?_
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (_ • readings r x : Measure ℝ).real E ≤ (readings r y).real E
    rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (sub_nonneg.mpr hi.le)]
    linarith only [(two_sided r hx h hy he).1]
  · linarith only [(two_sided r hx h hy MeasurableSet.univ).2]

theorem zero_dominated :
    readings r x ≪ readings r y := by
  have p := (reading_control r hx h hy).minor
  intro E hE
  have e := le_antisymm ((p E).trans_eq hE) bot_le
  rw [Measure.smul_apply,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (fraction_range r hx h hy).2)).ne'

#print axioms XuGap.SeaRatio.reading_control
#print axioms XuGap.SeaRatio.zero_dominated

end XuGap.SeaRatio
