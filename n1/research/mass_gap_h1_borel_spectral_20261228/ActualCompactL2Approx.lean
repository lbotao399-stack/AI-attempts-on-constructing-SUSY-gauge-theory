import XuGap.JointSpectrum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.CompactlySupported
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
open CompactlySupported CompactlySupportedContinuousMap
namespace XuGap

theorem boundedSymbol_approx_compactL2 (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (μ : Measure FourMomentum) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C_c(FourMomentum,ℂ), (∫ p, ‖f p-g p‖^2 ∂μ) ≤ ε := by
  obtain ⟨hm,C,hC⟩ := hf
  have hmem : MemLp f (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  obtain ⟨g,hcompact,herr,hcont,_⟩ :=
    hmem.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0:ℝ) < 2) hε
  exact ⟨⟨⟨g,hcont⟩,hcompact⟩, by simpa [Real.rpow_natCast] using herr⟩

#print axioms XuGap.boundedSymbol_approx_compactL2
end XuGap
