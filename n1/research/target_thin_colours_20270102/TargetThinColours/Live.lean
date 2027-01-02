import TargetThinColours.Absolute

/-! The resolved polynomials are nonnegative after multiplication by the common normalized Wilson density, point by point in the original links. -/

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
def law (β : ℝ) (c : SU2 → ℝ) (r : Fin j → Root N) (U : GaugeField (N*2)) : ℂ :=
  nativeDensity β c (singlet r) U / vacuumZ N β c

theorem law_physical (β : ℝ) (c : SU2 → ℝ) (r : Fin j → Root N)
    (q : List (Root N)) (hn : q.Nodup) (h : ∀ i, r i ∈ q) (U : GaugeField (N*2)) :
    law β c r U =
      nativeDensity β c (q.map (fun x => normal (curve N U x)
        (Fintype.card (Row r x)))).prod U / vacuumZ N β c := by
  rw [law,physical_word r q hn h U]

theorem law_atoms (β : ℝ) (c : SU2 → ℝ) (r : Fin j → Root N)
    (U : GaugeField (N*2)) :
    law β c r U =
      ∑ u ∈ choices r, TargetOccupationCoefficients.atom β c (List.ofFn (placeAll r u)) U := by
  simp [law,singlet,TargetOccupationCoefficients.atom,nativeDensity,Finset.mul_sum,Finset.sum_div]

theorem law_pos (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N)
    (U : GaugeField (N*2)) : 0 ≤ law β c r U := by
  rw [law_atoms]
  refine sum_nonneg fun u hu => ?_
  exact atom_nonneg β hc _ (List.nodup_ofFn.mpr ((mem_choices _ _).mp hu)) U

theorem law_integrable (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    Integrable (law β c r) (gaugeMeasure (N*2)) :=
  (nativeDensity_integrable N β c hc (singlet r)).div_const _

theorem law_read (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    (∫ U, law β c r U ∂gaugeMeasure (N*2)) = cost β hc r := by
  simp only [law,integral_div]
  rfl

theorem equality_tv (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    (∫ U, ‖law β c r U‖ ∂gaugeMeasure (N*2)) = ‖integralWord β c r (List.ofFn r).dedup‖ := by
  apply Complex.ofReal_injective
  rw [from_density β hc,real_norm (cost_ge β hc r),← law_read β hc,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  exact real_norm (law_pos β hc r U)

end
end TargetThinColours

#print axioms TargetThinColours.law
#print axioms TargetThinColours.law_physical
#print axioms TargetThinColours.law_atoms
#print axioms TargetThinColours.law_pos
#print axioms TargetThinColours.law_integrable
#print axioms TargetThinColours.law_read
#print axioms TargetThinColours.equality_tv
