import SeaFilter.Retained

/-! Positive spectral atoms use the original joint trace. Measurability follows from signed rows, with no eigenbasis selection. -/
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

def spectralAtoms (s : ActualU1ResidualStage) (U : Field s) : Measure ℝ :=
  ∑ c ∈ spectrumRows U, ENNReal.ofReal (sea s U * response U s.mass c) • Measure.dirac c

include hs

theorem atom_pos (U : Field s) {c : ℝ} (hc : c ∈ spectrumRows U) :
    0 ≤ sea s U * response U s.mass c := by
  by_cases he : sea s U = 0
  · rw [he,zero_mul]
  exact mul_nonneg (sea_nonneg s hs U) (response_nonneg (sea_active s hs he) hc)

theorem spectral_apply {W : Set ℝ} (hW : MeasurableSet W) (U : Field s) :
    spectralAtoms s U W = ENNReal.ofReal (sea s U * inside U s.mass W) := by
  rw [spectralAtoms,Measure.finset_sum_apply,inside,Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun _ h => atom_pos hs U (mem_window h).1),
    inWindow, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Measure.smul_apply,Measure.dirac_apply' _ hW]
  by_cases h : c ∈ W <;> simp [h]

theorem ft_meas (i : Fin 4) {v : ℝ → ℂ} (hv : Measurable v) : Measurable (ft s i v) := by
  rw [funext (sum_rows (s:=s) i v)]
  refine Finset.measurable_sum _ fun j _ => ?_
  change Measurable (rowMass s i j v)
  rw [funext (negative_row hs i j v)]
  exact (observed_meas hs (walk_control i j).meas (paired_control (read_control j)).meas
    (hv.comp measurable_snd)).neg

theorem gather_meas {v : ℝ → ℂ} (hv : Measurable v) : Measurable (gathered s v) := by
  rw [funext (gather_eq hs v)]
  have hd : Measurable (dual v) := Complex.continuous_conj.measurable.comp hv
  exact Finset.measurable_sum _ fun i _ =>
    (ft_meas hs i hv).add (Complex.continuous_conj.measurable.comp (ft_meas hs i hd))

theorem atoms_borel : Measurable (spectralAtoms s) := by
  refine Measure.measurable_of_measurable_coe _ fun W hW => ?_
  have e : Measurable (fun U => (gathered s (select W) U).re) :=
    Complex.continuous_re.measurable.comp (gather_meas hs (select_meas hW))
  simp only [read_window,Complex.ofReal_re] at e
  simp_rw [spectral_apply hs hW]
  exact e.ennreal_ofReal

#print axioms XuGap.SeaFilter.spectralAtoms
#print axioms XuGap.SeaFilter.atom_pos
#print axioms XuGap.SeaFilter.spectral_apply
#print axioms XuGap.SeaFilter.ft_meas
#print axioms XuGap.SeaFilter.gather_meas
#print axioms XuGap.SeaFilter.atoms_borel

end XuGap.SeaFilter
