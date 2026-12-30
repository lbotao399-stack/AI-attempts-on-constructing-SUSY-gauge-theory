import PuReverse
import PuBlend
import PuPolar
import PuCluster

/-!
# Intrinsic characterizations of a pure vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

theorem convex : ConvexClaim := by
  intro T n
  exact ⟨extreme_parts n,parts_extreme n⟩

theorem irreducible : IrreducibleClaim := by
  intro T s n
  exact ⟨(convex n).trans ⟨parts_scalar s,scalar_parts s n⟩,fixed_scalar s⟩

theorem purity : PurityClaim := by
  intro T s a n
  have w := SpacetimeMixing.criterion T.U (T.Ω : T.H) n s.vacuum_trans
  exact ⟨convex n,⟨parts_scalar s,scalar_parts s n⟩,⟨scalar_fixed s a,fixed_scalar s⟩,
    w,⟨fun h => scalar_cluster s a n (fixed_scalar s (w.mpr h)),
      fun h => w.mp (cluster_unique s a h)⟩⟩

#print axioms SectorPurity.convex
#print axioms SectorPurity.irreducible
#print axioms SectorPurity.purity
end SectorPurity
