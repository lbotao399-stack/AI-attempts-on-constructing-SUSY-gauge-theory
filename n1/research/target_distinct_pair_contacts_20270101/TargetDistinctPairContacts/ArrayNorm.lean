import TargetDistinctPairContacts.Density
import TargetDistinctPairContacts.Window

/-! An exact weighted integral of the sum of absolute values, before any cancellations. -/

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
theorem flatten_window :
    windowSum β hc g =
      1/2 * ∑ i : Slot N, ∑ j : Slot N, g i.1 j.1 * edge β hc i j := by
  rw [windowSum,Fintype.sum_prod_type (α₁ := Paper.Lattice N) (α₂ := Fin 3 × Bool),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [Fintype.sum_prod_type (α₁ := Paper.Lattice N) (α₂ := Fin 3 × Bool)]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [intensity,mul_left_comm]
  simp only [Finset.mul_sum]

def envelope (β : ℝ) (c : SU2 → ℝ) (g : Paper.Lattice N → Paper.Lattice N → ℝ)
    (U : GaugeField (N*2)) : ℝ :=
  1/2 * ∑ i : Slot N, ∑ j : Slot N, g i.1 j.1 * ‖density β c i j U‖

include hc in
theorem envelope_integrable :
    Integrable (envelope β c g) (gaugeMeasure (N*2)) := by
  unfold envelope
  refine Integrable.const_mul (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => ?_) _
  exact (density_integrable β hc i j).norm.const_mul _

theorem actual_window :
    ∫ U, envelope β c g U ∂gaugeMeasure (N*2) = windowSum β hc g := by
  unfold envelope
  have t (i j : Slot N) := (density_integrable β hc i j).norm.const_mul (g i.1 j.1)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => t i j),flatten_window]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => t i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,density_norm β hc]

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.flatten_window
#print axioms TargetDistinctPairContacts.envelope
#print axioms TargetDistinctPairContacts.envelope_integrable
#print axioms TargetDistinctPairContacts.actual_window
