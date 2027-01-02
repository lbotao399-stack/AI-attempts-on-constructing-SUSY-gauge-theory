import TargetThinColours.Ordered
import TargetThinColours.Source

/-! Unnormalized Wilson integration of the resolved contact fields. Only the final answer is divided by the original vacuum. -/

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
def integralWord (β : ℝ) (c : SU2 → ℝ) (r : Fin j → Root N) (q : List (Root N)) : ℂ :=
  (∫ U : GaugeField (N*2), nativeDensity β c
    (q.map (fun x => normal (curve N U x) (Fintype.card (Row r x)))).prod U
    ∂gaugeMeasure (N*2)) / vacuumZ N β c

theorem integral_eq (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N)
    (q : List (Root N)) (hn : q.Nodup) (h : ∀ i, r i ∈ q) :
    integralWord β c r q = cost β hc r := by
  unfold integralWord
  simp_rw [← physical_word r q hn h]
  rfl

theorem from_density (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    integralWord β c r (List.ofFn r).dedup = cost β hc r := by
  apply integral_eq β hc _ _ (List.nodup_dedup _)
  exact fun i => List.mem_dedup.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem physical_nonneg (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    0 ≤ integralWord β c r (List.ofFn r).dedup := by
  rw [from_density β hc]
  exact cost_ge β hc r

def multiplicity (r : Fin j → Root N) : ℕ :=
  ∏ x : Root N, Nat.descFactorial 3 (Fintype.card (Row r x))

theorem multiplicity_eq (r : Fin j → Root N) : multiplicity r = (choices r).card := by
  rw [multiplicity,volume]
  simp [Nat.descFactorial_eq_factorial_mul_choose,Row,Fintype.card_subtype]

theorem native_degree (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    amplitude N β hc j =
      (∑ r : Fin j → Root N, (multiplicity r : ℂ) *
        integralWord β c r (List.ofFn r).dedup) / j.factorial := by
  simp_rw [multiplicity_eq,from_density β hc]
  rw [amplitude,labelled_eq]

end
end TargetThinColours

#print axioms TargetThinColours.integralWord
#print axioms TargetThinColours.integral_eq
#print axioms TargetThinColours.from_density
#print axioms TargetThinColours.physical_nonneg
#print axioms TargetThinColours.multiplicity
#print axioms TargetThinColours.multiplicity_eq
#print axioms TargetThinColours.native_degree
