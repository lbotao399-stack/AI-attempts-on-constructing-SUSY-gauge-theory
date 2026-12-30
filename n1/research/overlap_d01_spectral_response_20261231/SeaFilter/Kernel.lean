import SeaFilter.Measure

/-! The same measure integrates arbitrary complex disk tests, not just indicators of windows. -/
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
open ProbabilityTheory

include hs

theorem atom_integral (U : Field s) (v : ℝ → ℂ) :
    (∫ c, v c ∂spectralAtoms s U) = gathered s v U := by
  rw [spectralAtoms,integral_finset_sum_measure]
  · rw [gathered,Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (atom_pos hs U hc),
      Complex.real_smul,Complex.ofReal_mul]
    ring
  · exact fun _ _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top

theorem raw_integral {v : ℝ → ℂ} (hi : Integrable v (rawLaw s)) :
    (∫ c, v c ∂rawLaw s) = ∫ U, gathered s v U ∂links s := by
  let K : Kernel (Field s) ℝ := ⟨spectralAtoms s,atoms_borel hs⟩
  change Integrable v (K ∘ₘ links s) at hi
  rw [Measure.comp_eq_comp_const_apply] at hi
  change (∫ c, v c ∂(K ∘ₘ links s)) = _
  rw [Measure.comp_eq_comp_const_apply,Kernel.integral_comp hi,Kernel.const_apply]
  simp_rw [← atom_integral hs]
  rfl

theorem represent_common {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    common s v = ∫ c, v c ∂law s := by
  haveI := finite_raw hs
  have hi : Integrable v (rawLaw s) :=
    (integrable_const (1:ℝ)).mono' hv.aestronglyMeasurable (Filter.Eventually.of_forall bv)
  rw [law,integral_smul_measure,raw_integral hs hi,integrated hs hv bv,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (scale_pos hs).le),Complex.real_smul,
    Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos hs).ne'),
    one_mul]

#print axioms XuGap.SeaFilter.atom_integral
#print axioms XuGap.SeaFilter.raw_integral
#print axioms XuGap.SeaFilter.represent_common

end XuGap.SeaFilter
