import SectorGap.Equivalence
import SectorGap.SpinGram
import SectorGap.PointTransfer
import SectorGap.ZeroLift
import LatticeDag.Split.Root

/-!
# A test involving only the zero-mass regulator

The common renormalization is fixed before these tests. They can be
specified with no continuum theory, kernels, disintegration or unnamed
functional. The labels use the time reflection of the lattice.
-/

noncomputable section
open scoped Topology
open Filter GoT LatticeGap LatticeDag LatticeDag.FieldNodes

namespace SectorGap.Point

theorem regulator {P : Programme} {X : LatticeGap.Xi.Auxiliary P} {E : Euclid P}
    {D : BoundsSplit.Notes P.tr} {n : Names} {o : LatticeDag.Ordered.Fields P}
    (part : SectorPart P E D X n o) (p : PointFunctions P E)
    (star : ∀ s, (E.o s).star = NameList.ρ) (h : Regulator (zeroRen X)) : All E := by
  intro s
  exact extract h ((fixed_period part).equiv s) (p s) (star s)

end SectorGap.Point

#print axioms SectorGap.Point.regulator
