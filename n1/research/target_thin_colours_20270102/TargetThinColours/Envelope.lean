import TargetThinColours.Live

/-! At every order the total variation of the resolved signed field evaluations has exactly the positive tagged price. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
def layer (β : ℝ) (c : SU2 → ℝ) (j : ℕ) (U : GaugeField (N*2)) : ℝ :=
  (∑ r : Fin j → Root N, (multiplicity r : ℝ) * ‖law β c r U‖) / j.factorial

theorem layer_int (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    Integrable (layer (N:=N) β c j) (gaugeMeasure (N*2)) :=
  (integrable_finsetSum _ fun r _ =>
    ((law_integrable β hc r).norm.const_mul (multiplicity r : ℝ))).div_const _

theorem integral_layer (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    (∫ U, layer (N:=N) β c j U ∂gaugeMeasure (N*2)) = amount N β c j := by
  unfold layer amount
  rw [integral_div,integral_finsetSum]
  · simp_rw [integral_const_mul,equality_tv β hc]
  · exact fun r _ => (law_integrable β hc r).norm.const_mul _

def envelope (β : ℝ) (c : SU2 → ℝ) (t : ℝ) (U : GaugeField (N*2)) : ℝ :=
  ∑ j ∈ range ((nativePoly N β c true).natDegree + 1), layer β c j U * t^j

theorem envelope_int (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℝ) :
    Integrable (envelope (N:=N) β c t) (gaugeMeasure (N*2)) :=
  integrable_finsetSum _ fun j _ => (layer_int N β hc j).mul_const _

theorem integral_envelope (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℝ) :
    (∫ U, envelope (N:=N) β c t U ∂gaugeMeasure (N*2)) = measured N β c t := by
  unfold envelope measured
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const,integral_layer N β hc]
  · exact fun j _ => (layer_int N β hc j).mul_const _

end
end TargetThinColours

#print axioms TargetThinColours.layer
#print axioms TargetThinColours.layer_int
#print axioms TargetThinColours.integral_layer
#print axioms TargetThinColours.envelope
#print axioms TargetThinColours.envelope_int
#print axioms TargetThinColours.integral_envelope
