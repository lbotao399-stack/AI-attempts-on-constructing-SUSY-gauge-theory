import TargetThinOrders.Application
import TargetBilinearContacts.Array

/-! The additive mass coefficients of the original lattice are the ordinary moments divided by factorials. The integrals on both sides use exactly one vacuum. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem additive_read (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ)
    (hj : j ≤ pfDegree N) :
    TargetCenteredSusceptibility.read N β c hc ((bareAddMark N)^j) =
      (j.factorial : ℂ) * (nativePoly N β c false).coeff j := by
  rw [native_coeff _ _ _ _ _ (card_limit hj)]
  have eq : jetDensity (N := N) β c false j =
      fun U => nativeDensity β c ((bareAddMark N)^j) U / (j.factorial : ℂ) := by
    funext U
    simp only [jetDensity, nativeDensity, nativeB, Bool.false_eq_true, if_false, nativeA,
      raw_mark_eq]
  rw [eq,integral_div]
  change (∫ U, nativeDensity β c ((bareAddMark N)^j) U ∂gaugeMeasure (N*2)) /
      vacuumZ N β c = _
  rw [← mul_div_assoc, mul_div_cancel₀ _ (by exact_mod_cast j.factorial_ne_zero)]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.additive_read
