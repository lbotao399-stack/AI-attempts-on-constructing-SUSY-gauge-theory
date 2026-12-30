import MassLift.Criteria
import MassLift.Carried
import MassLift.Seven
import MassLift.CommonBounds

/-! The remaining assumptions in the application to the lattice statement. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeGap.Xi (Auxiliary)
open LatticeDag.BoundsSplit
variable {P : Programme} {E : FieldNodes.Euclid P} {X : Auxiliary P} {D : Notes P.tr}
open Module

/-- The seven unchanged small-torus and symmetry hypotheses used below. -/
structure Remaining (P : Programme) (E : FieldNodes.Euclid P) (X : Auxiliary P) : Prop where
  words : LatticeDag.Xi.SeparatedWords P E
  ward : LatticeDag.Xi.EuclideanWard P
  pair : LatticeDag.Xi.TwistedPair X
  bound : LatticeDag.Xi.PeriodicBound X
  loc : LatticeDag.Xi.PeriodicLocal X E
  null : LatticeDag.Xi.NullInP X
  same : LatticeDag.Xi.SameExpansion X

def FromWeightEight (P : Programme) (E : FieldNodes.Euclid P) : Prop :=
  ∀ (s : Selection P.R) (n : ℕ), 8 ≤ n →
    finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤
    finrank ℂ ↥(FieldNodes.null (E.G s) ⊓ Label.dim n)

theorem equations (a : FromWeightEight P E) : FieldNodes.FieldEquations P E := by
  intro s n
  rcases le_or_gt 8 n with h|h
  · exact a s n h
  · exact free_rank_seven _ (by omega)

theorem recover_leaves (h : BoundsLeaves P.R D) (r : OneMap.Renorm X D)
    (f : FieldNodes.LatticeFacts P E) (cl : FieldNodes.ClosedLeaves)
    (fr : FieldNodes.FreeLimit P E) (ch : FieldNodes.Chosen P E)
    {n : FieldNodes.Names} (names : FieldNodes.Named P (withPlus n))
    (x : Remaining P E X) (a : Sampled X) : XiLeaves P E X where
  words := x.words
  ward := x.ward
  pair := x.pair
  phi := phi_is_plus names
  mass := (criterion fr h r).2 a
  bound := x.bound
  limits := periodicLimits (bounds h r) x.bound
  loc := x.loc
  null := x.null
  same := x.same
  carried := (align r h.mass).carried f cl ch fr x.words x.null

#print axioms MassLift.Remaining
#print axioms MassLift.FromWeightEight
#print axioms MassLift.equations
#print axioms MassLift.recover_leaves

end MassLift
end
