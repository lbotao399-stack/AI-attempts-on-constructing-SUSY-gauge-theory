import TargetDistinctPairContacts.ArrayNorm

/-! Complex coefficients may be chosen after the gauge field is known. The bound is the absolute integral on the original measure. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
variable (β : ℝ) (hc : IsCutoff c)
variable (g : Paper.Lattice N → Paper.Lattice N → ℝ)
def response (β : ℝ) (c : SU2 → ℝ)
    (a : Slot N → Slot N → GaugeField (N*2) → ℂ) (U : GaugeField (N*2)) : ℂ :=
  1/2 * ∑ i : Slot N, ∑ j : Slot N, a i j U * density β c i j U

theorem dominates (a : Slot N → Slot N → GaugeField (N*2) → ℂ)
    (U : GaugeField (N*2)) (h : ∀ i j, ‖a i j U‖ ≤ g i.1 j.1) :
    ‖response β c a U‖ ≤ envelope β c g U := by
  rw [response,envelope,norm_mul,show ‖(1/2 : ℂ)‖ = (1/2 : ℝ) by norm_num]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)

theorem adaptive (a : Slot N → Slot N → GaugeField (N*2) → ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) (gaugeMeasure (N*2)))
    (h : ∀ᵐ U ∂gaugeMeasure (N*2), ∀ i j, ‖a i j U‖ ≤ g i.1 j.1) :
    Integrable (response β c a) (gaugeMeasure (N*2)) ∧
    ∫ U, ‖response β c a U‖ ∂gaugeMeasure (N*2) ≤ windowSum β hc g := by
  have t : AEStronglyMeasurable (response β c a) (gaugeMeasure (N*2)) := by
    have m : AEStronglyMeasurable
        (∑ i, ∑ j, a i j * density β c i j) (gaugeMeasure (N*2)) :=
      Finset.aestronglyMeasurable_sum _ fun i _ =>
        Finset.aestronglyMeasurable_sum _ fun j _ =>
          (ha i j).mul (density_integrable β hc i j).aestronglyMeasurable
    unfold response
    simpa only [Finset.sum_apply,Pi.mul_apply] using
      m.const_mul (1/2 : ℂ)
  have u := envelope_integrable β hc g
  have w := h.mono fun U s => dominates (c:=c) β g a U s
  have z := u.mono' t w
  refine ⟨z,?_⟩
  rw [← actual_window β hc g]
  exact integral_mono_ae z.norm u w

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.response
#print axioms TargetDistinctPairContacts.dominates
#print axioms TargetDistinctPairContacts.adaptive
