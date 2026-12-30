import SeaSpectator.Result
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Atomic variation on the original field and spectral height. The kernel need not have constant mass. -/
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
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
open scoped ENNReal

def atoms (s : ActualU1ResidualStage) (f w : Family s) (U : Field s) :
    Measure (Field s × ℝ) :=
  ∑ c ∈ support s U, ENNReal.ofReal ‖chargeAt s f w U c‖ • Measure.dirac (U,c)

theorem atoms_apply (s : ActualU1ResidualStage) (f w : Family s)
    {D : Set (Field s × ℝ)} (hD : MeasurableSet D) (U : Field s) :
    atoms s f w U D =
      ENNReal.ofReal ((observed s f w (D.indicator (maximizing s f w)) U).re) := by
  unfold atoms observed SeaSpectator.packet
  rw [Measure.finset_sum_apply, Complex.re_sum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [Measure.smul_apply,Measure.dirac_apply' _ hD]
    by_cases h : (U,c) ∈ D
    · simp [h,maximizing,witness,coefficient,hc,phase_read]
    · simp [h]
  · intro c hc
    by_cases h : (U,c) ∈ D
    · simp [h,maximizing,witness,coefficient,hc,phase_read]
    · simp [h]

include hs in
theorem atoms_meas (hf : Measurable f) (hw : Measurable w) :
    Measurable (atoms s f w) := by
  refine Measure.measurable_of_measurable_coe _ fun D hD => ?_
  simp_rw [atoms_apply s f w hD]
  exact (Complex.continuous_re.measurable.comp
    (observed_meas hs hf hw ((maximum_meas hs hf hw).indicator hD))).ennreal_ofReal

include hs in
theorem atoms_mass (f w : Family s) (U : Field s) :
    atoms s f w U Set.univ = ENNReal.ofReal (densityTV s f w U) := by
  rw [atoms_apply s f w MeasurableSet.univ,Set.indicator_univ,maximum_point hs,
    Complex.ofReal_re]

#print axioms XuGap.SeaRecords.atoms
#print axioms XuGap.SeaRecords.atoms_apply
#print axioms XuGap.SeaRecords.atoms_meas
#print axioms XuGap.SeaRecords.atoms_mass

end XuGap.SeaRecords
