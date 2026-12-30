import SeaFilter.Atomic

/-! A positive Borel measure on the physical heights, retaining the actual finite-volume denominator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

open scoped ENNReal

def rawLaw (s : ActualU1ResidualStage) : Measure ℝ :=
  (links s).bind (spectralAtoms s)

def law (s : ActualU1ResidualStage) : Measure ℝ :=
  ENNReal.ofReal (scale s)⁻¹ • rawLaw s

include hs

theorem total_weight : weightOf s Set.univ = amplitude s := by
  simp only [weightOf,select,Set.indicator_univ,unfiltered hs,Complex.ofReal_re]

theorem raw_event {W : Set ℝ} (hW : MeasurableSet W) :
    rawLaw s W = ENNReal.ofReal (scale s * weightOf s W) := by
  rw [rawLaw,Measure.bind_apply hW (atoms_borel hs).aemeasurable,← event_mass hs hW]
  simp_rw [spectral_apply hs hW]
  refine (ofReal_integral_eq_lintegral_ofReal (inside_integrable hs hW) ?_).symm
  filter_upwards with U
  rw [inside,Finset.mul_sum]
  exact Finset.sum_nonneg fun c hc => atom_pos hs U (mem_window hc).1

theorem law_apply {W : Set ℝ} (hW : MeasurableSet W) :
    law s W = ENNReal.ofReal (weightOf s W) := by
  rw [law,Measure.smul_apply,smul_eq_mul,raw_event hs hW,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (scale_pos hs).le),← mul_assoc,
    inv_mul_cancel₀ (scale_pos hs).ne',one_mul]

theorem mass_univ : law s Set.univ = ENNReal.ofReal (amplitude s) := by
  rw [law_apply hs MeasurableSet.univ,total_weight hs]

theorem finite_raw : IsFiniteMeasure (rawLaw s) :=
  ⟨by rw [raw_event hs MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

theorem finite_law : IsFiniteMeasure (law s) :=
  ⟨by rw [mass_univ hs]; exact ENNReal.ofReal_lt_top⟩

theorem window_real {W : Set ℝ} (hW : MeasurableSet W) :
    (law s).real W = weightOf s W := by
  rw [Measure.real,law_apply hs hW,ENNReal.toReal_ofReal (weight_nonneg hs hW)]

#print axioms XuGap.SeaFilter.rawLaw
#print axioms XuGap.SeaFilter.law
#print axioms XuGap.SeaFilter.total_weight
#print axioms XuGap.SeaFilter.raw_event
#print axioms XuGap.SeaFilter.law_apply
#print axioms XuGap.SeaFilter.mass_univ
#print axioms XuGap.SeaFilter.finite_raw
#print axioms XuGap.SeaFilter.finite_law
#print axioms XuGap.SeaFilter.window_real

end XuGap.SeaFilter
