import TargetDistinctPairContacts.Sites

/-! Before the gauge integral each distinct ordered pair contributes its exact norm to the positive measure. -/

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
def density (β : ℝ) (c : SU2 → ℝ) (i j : Slot N) (U : GaugeField (N*2)) : ℂ :=
  if i = j then 0
  else nativeDensity β c (mark i 1 * mark j 1) U / vacuumZ N β c

include hc in
theorem density_integrable (i j : Slot N) :
    Integrable (fun U => density β c i j U) (gaugeMeasure (N*2)) := by
  by_cases h : i = j
  · simp [density,h]
  · simpa only [density,h,if_false] using
      (nativeDensity_integrable N β c hc (mark i 1 * mark j 1)).div_const (vacuumZ N β c)

include hc in
theorem density_nonneg (i j : Slot N) (U : GaugeField (N*2)) :
    0 ≤ density β c i j U := by
  by_cases h : i = j
  · simp [density,h]
  · simpa [density,word,h] using
      pointwise β hc U [i,j] (by simp [h]) zero_le_one le_rfl

theorem density_integral (i j : Slot N) :
    (∫ U, density β c i j U ∂gaugeMeasure (N*2)).re = edge β hc i j := by
  by_cases h : i = j
  · simp [density,h,edge]
  · simp only [edge,density,h,if_false,integral_div]
    rfl

theorem density_norm (i j : Slot N) :
    ∫ U, ‖density β c i j U‖ ∂gaugeMeasure (N*2) = edge β hc i j := by
  have e (U : GaugeField (N*2)) :
      ‖density β c i j U‖ = Complex.reCLM (density β c i j U) :=
    norm_is_real (density_nonneg β hc i j U)
  simp_rw [e]
  rw [Complex.reCLM.integral_comp_comm (density_integrable β hc i j)]
  exact density_integral β hc i j

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.density
#print axioms TargetDistinctPairContacts.density_integrable
#print axioms TargetDistinctPairContacts.density_nonneg
#print axioms TargetDistinctPairContacts.density_integral
#print axioms TargetDistinctPairContacts.density_norm
