import LatticeDag.Root
import SectorGap.Magnetic
import SectorGap.ChargeFacts
import SectorGap.UVNull

/-!
# The reduced programme inputs

The fields are those of LatticeDag.ProgrammePart (Claude, Hope7Happiness,
#1862 and #1952) with the separate FreeLimitLevel hypothesis deleted.
UV.null_of_sectors recovers its only use after disintegration.
Replace the decay comparison by its two nonvanishing consequences.
-/

open LatticeGap LatticeDag

namespace SectorGap

/-- XiLeaves with a finite cover in place of the pointwise lower bound. -/
structure RecurringXi (P : Programme) (E : FieldNodes.Euclid P) (X : Xi.Auxiliary P) : Prop where
  pair : Covered X
  bound : Xi.PeriodicBound X
  limits : Xi.PeriodicLimits X
  loc : Xi.PeriodicLocal X E
  null : Xi.NullInP X
  same : Xi.SameExpansion X

structure SectorPart (P : Programme) (E : FieldNodes.Euclid P) (D : BoundsSplit.Notes P.tr)
    (X : Xi.Auxiliary P) (n : FieldNodes.Names) (o : Ordered.Fields P) : Prop where
  renorm : OneMap.Renorm X D
  contact : Ordered.Contact D o
  ordered : Ordered.Leaves X D E n o
  bounds : BoundsLeaves D
  fields : FieldLeaves P E D n
  adjoint : FieldNodes.AdjointIsReflection E D
  equations : FieldNodes.FieldEquations P E
  chosen : FieldNodes.Chosen P E
  sectors : FieldNodes.SectorFreeLimit P
  named : FieldNodes.Named P n
  name : Xi.PlusName n
  oddNames : Energy.OddNames n
  flux : Energy.FluxFormula D n
  cons : Energy.ConservedBeside P n
  charges : ChargeFacts P
  ring : RingLeaves P
  xi : RecurringXi P E X

/-- An existing programme can use the new consumer directly. -/
theorem sectorPart_of_programme {P : Programme} {E : FieldNodes.Euclid P}
    {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P} {n : FieldNodes.Names}
    {o : Ordered.Fields P} (u : ProgrammePart P E D X n o) : SectorPart P E D X n o :=
  ⟨u.renorm, u.contact, u.ordered, u.bounds, u.fields, u.adjoint, u.equations, u.chosen, u.sectors,
    u.named, u.name, u.oddNames, u.flux, u.cons, ChargeFacts.from_leaves u.charges, u.ring,
    ⟨Covered.of_pair u.xi.pair, u.xi.bound, u.xi.limits, u.xi.loc, u.xi.null, u.xi.same⟩⟩

end SectorGap
#print axioms SectorGap.sectorPart_of_programme
