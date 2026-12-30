import MixPolynomial
import MixProd
import MixAdj
import MixPure
import MixReduced
import WkEnd

/-!
# Both clustering assertions for the reduced inputs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem spatial : SpatialClaim := by
  intro T s ι F X h d
  refine local_cluster s (F := F) (X := X) ?_
  simpa only [h,abs_zero,sub_zero]

theorem reduced : ReducedClaim := by
  intro T j c o b
  have s := WeakWard.restore j c o b
  constructor
  · intro ι F X h
    exact (criterion T.U T.Ω s.vacuum_norm s.vacuum_trans).mp s.vacuum_unique h
  · intro ι F X h
    exact local_cluster s h

#print axioms SpacetimeMixing.spatial
#print axioms SpacetimeMixing.reduced
end SpacetimeMixing
