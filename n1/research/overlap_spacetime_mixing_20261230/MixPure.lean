import MixLocal

/-!
# The equal-time and full spacelike versions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

def SpatialClaim : Prop :=
  ∀ {T : Theory}, SYM T → ∀ {ι : Type} {F : Filter ι} {X : ι → E4},
    (∀ i, X i 0 = 0) → Tendsto (fun i => √(spaceSq (X i))) F atTop →
    ∀ A ∈ localPoly T, ∀ v w : T.U.smooth, Cluster T A v w F X

#print axioms SpacetimeMixing.SpatialClaim
end SpacetimeMixing
