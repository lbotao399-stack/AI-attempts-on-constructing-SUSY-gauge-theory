import TargetThinOrders.Application
import TargetBilinearContacts.Array

/-! The actual centered bilinear summed over all sites. Its scalar offset is the number of complete charge pairs. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
def neutral (N : ℕ+) : Grassmann N :=
  (1/2 : ℂ) • ∑ u : Bool, full N u

theorem offset (N : ℕ+) :
    neutral N = bareAddMark N - (pfDegree N : ℂ) • (1 : Grassmann N) := by
  rw [neutral, ← shifted (trivialField (N*2)), shiftedMark_eq, pfDegree_eq]
  push_cast
  rfl

def recovery (Z : Matrix Paper.Field Paper.Field ℂ) (r : Bool → ℂ) : Prop :=
  ∀ v, ∑ u, r u * Z (.bilinear u) (.bilinear v) = 1

theorem calibrated (N : ℕ+) {r : Bool → ℂ} (h : recovery Z r) :
    ∑ u, (r u / 2) • column N Z u = neutral N := by
  rw [neutral,← recover N r h,smul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [smul_smul,show (1/2:ℂ) * r u = r u / 2 by ring]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.neutral
#print axioms TargetThinSinglets.offset
#print axioms TargetThinSinglets.recovery
#print axioms TargetThinSinglets.calibrated
