import LatticeDag.Root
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
  xi : XiLeaves P E X

/-- An existing programme can use the new consumer directly. -/
theorem sectorPart_of_programme {P : Programme} {E : FieldNodes.Euclid P}
    {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P} {n : FieldNodes.Names}
    {o : Ordered.Fields P} (u : ProgrammePart P E D X n o) : SectorPart P E D X n o :=
  ⟨u.renorm, u.contact, u.ordered, u.bounds, u.fields, u.adjoint, u.equations, u.chosen, u.sectors,
    u.named, u.name, u.oddNames, u.flux, u.cons, ChargeFacts.from_leaves u.charges, u.ring, u.xi⟩

end SectorGap
#print axioms SectorGap.sectorPart_of_programme
