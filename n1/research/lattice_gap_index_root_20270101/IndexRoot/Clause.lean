import NullTwist.Restore

/-! The condition `turn` of the roots is `NullTwist.exteriorTest o.R0 D.G` (#2820, GPT-6.3 Astra, operator Guo Shaoyang). `NullTwist.exterior_charge` derives the former leaf `ChargeTwo` from it, by the index theorem on finite lattices.

`LateEach` is the earlier form of the condition. It asks for more: that the lattice field of each projected generator is an eigenvector of the quarter turn as a polynomial in the letters. The test asks this only for its value in the exterior algebra. So `LateEach` gives the test, and a map that commutes with the quarter turn on every lattice passes it. The converse fails: the same lattice fields can come from a map with `LateEach` and from one without it. -/

noncomputable section
open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory OrderedIndex
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
namespace IndexRoot

/-- The earlier condition on the map, one generator at a time. It is sufficient for the test. -/
def LateEach {tr : Trajectory} (R : Renormalization tr) (G : Set Label) : Prop :=
  ∀ W ∈ G, Late R {W}

variable {tr : Trajectory} {R : Renormalization tr} {G : Set Label}

theorem LateEach.exterior (h : LateEach R G) : NullTwist.exteriorTest R G := NullTwist.from_each h

/-- A map that commutes with the quarter turn on every lattice passes the test. -/
theorem exterior_of_aligned (h : Aligned R) (G : Set Label) : NullTwist.exteriorTest R G := NullTwist.from_each fun W _ => h.late {W}

end IndexRoot

#print axioms IndexRoot.LateEach.exterior
#print axioms IndexRoot.exterior_of_aligned
