import TargetThinColours.Root

/-! The coincident singlet uses a common color sum before the gauge integral. A color cannot be assigned twice at the same site and chirality. -/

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
def singlet (r : Fin j → Root N) : Grassmann N :=
  ∑ u ∈ choices r, word (List.ofFn (placeAll r u)) 1

def cost (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) : ℂ :=
  TargetCenteredSusceptibility.read N β c hc (singlet r)

theorem cost_sum (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    cost β hc r = ∑ u ∈ choices r, weight β hc (placeAll r u) := by
  rw [cost,singlet,map_sum]
  rfl

theorem cost_ge (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    0 ≤ cost β hc r := by
  rw [cost_sum]
  exact sum_nonneg fun u hu => weight_nn β hc ((mem_choices _ _).mp hu)

theorem sum_roots (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    ∑ r : Fin j → Root N, cost β hc r =
      (j.factorial : ℂ) * (nativePoly N β c true).coeff j := by
  rw [← total_weight β hc, decompose]
  exact sum_congr rfl fun r _ => cost_sum β hc r

theorem vacuum_formula (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    cost β hc r =
    (∫ U, ∑ u ∈ choices r, nativeDensity β c (word (List.ofFn (placeAll r u)) 1) U ∂gaugeMeasure (N*2)) /
      vacuumZ N β c := by
  unfold cost singlet
  change (∫ U, nativeDensity β c _ U ∂gaugeMeasure (N*2)) / _ = _
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  simp [nativeDensity,Finset.mul_sum]

end
end TargetThinColours

#print axioms TargetThinColours.singlet
#print axioms TargetThinColours.cost
#print axioms TargetThinColours.cost_sum
#print axioms TargetThinColours.cost_ge
#print axioms TargetThinColours.sum_roots
#print axioms TargetThinColours.vacuum_formula
