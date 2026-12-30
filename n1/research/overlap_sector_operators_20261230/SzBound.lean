import SzClaim
import SzGraph

/-!
# A translate bound depending only on the operator and the smooth input
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

theorem orbit_bound : OrbitBound := by
  intro T A D d v
  let L : intertwiners T →L[ℂ] T.H := ⟨evaluate A v,continuous_evaluate (T := T) (A := A) (D := D) d v⟩
  refine ⟨‖L‖,norm_nonneg L,fun x => ?_⟩
  change ‖T.U.trans x (L (orbitOperator T (-x)))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) (orbit_norm T _))

#print axioms SectorLimit.orbit_bound
end SectorLimit
