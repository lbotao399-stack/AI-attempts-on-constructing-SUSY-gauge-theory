import MixPass
import MixFields
import MixSpan

/-!
# Weak clustering of all translated compact field polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem local_cluster : LocalClaim := by
  intro T s ι F X h A p v w
  refine on_operators ?_ A p
  intro l c
  refine approximate s l v w (on_vectors ?_)
  intro m d
  exact two_words s h m d l c w

#print axioms SpacetimeMixing.local_cluster
end SpacetimeMixing
