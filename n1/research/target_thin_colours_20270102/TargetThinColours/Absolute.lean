import TargetThinColours.Inflate

/-! The total cost is an absolute sum of integrated contact coefficients, with no absolute value inserted into the signed gauge integral. -/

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
open TargetThinPressure

def amount (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (j : ℕ) : ℝ :=
  (∑ r : Fin j → Root N, (multiplicity r : ℝ) *
    ‖integralWord β c r (List.ofFn r).dedup‖) / j.factorial

theorem amount_eq (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    (amount N β c j : ℂ) = amplitude N β hc j := by
  rw [amount,native_degree,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  exact real_norm (physical_nonneg β hc r)

def measured (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ range ((nativePoly N β c true).natDegree + 1), amount N β c j * t^j

theorem measured_eq (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℝ) :
    (measured N β c t : ℂ) = budget N β hc t := by
  simp only [measured,budget,Complex.ofReal_sum,Complex.ofReal_mul,amount_eq N β hc,
    Complex.ofReal_pow]

theorem mass_bounds (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 ≤ t) :
    ratio N β hc (gain*t) ≤ measured N β c t ∧
     measured N β c t ≤ ratio N β hc (3*t) := by
  simpa only [← measured_eq N β hc,Complex.ofReal_re] using
    And.intro (larger N β hc ht) (higher N β hc ht)

end
end TargetThinColours

#print axioms TargetThinColours.amount
#print axioms TargetThinColours.amount_eq
#print axioms TargetThinColours.measured
#print axioms TargetThinColours.measured_eq
#print axioms TargetThinColours.mass_bounds
