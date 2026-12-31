import PsdOrbit
import GoT.Lib.Labels

/-!
# The two spin signs are preserved by translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ParitySectors

variable {T : Theory} {v : T.H} {p : Bool}

theorem wing_mem : v ∈ wing T p ↔ T.U.lor (-1) v = if p then -v else v := Iff.rfl

theorem stable (a : v ∈ wing T p) (x : E4) : T.U.trans x v ∈ wing T p := by
  rw [wing_mem,T.U.covariant,lorentz_neg_one,wing_mem.mp a]
  cases p <;> simp

theorem small_wing : SmallWingClaim := by
  intro T p d v h
  exact small_orbit _ d v (stable h)

#print axioms ParitySectors.wing_mem
#print axioms ParitySectors.stable
#print axioms ParitySectors.small_wing
end ParitySectors
