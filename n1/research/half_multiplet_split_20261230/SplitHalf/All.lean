import SplitHalf.Compose
import SplitHalf.Turns
import SplitHalf.Spins

/-! # The old leaf from the smaller leaf, with all nodes proved -/

open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)

namespace SplitHalf

/-- **`Action.HalfMultiplet` from the smaller leaf** and facts that the root has at this place. -/
theorem halfMultiplet {P : Programme} {E : Euclid P} {n : Names} (core : HalfMultipletCore P) (rot : LatticeRotations E)
    (B : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) (named : Named P n) (dims : Action.NameDims n) (name : LatticeDag.Xi.PlusName n) (axial :
        QuarterAxial n)
    (frame : ShortDistanceFrame freeM P) : Action.HalfMultiplet P :=
  halfMultiplet_of_core plusTurn scalarOfTurns vectorOfTurns core rot B named dims name axial frame

theorem quarterAxial {n : Names} (h : AxialName n) : QuarterAxial n := quarterAxial_of_name axialTurn h

example : ∀ {P : Programme} {E : Euclid P} {n : Names}, HalfMultipletCore P → LatticeRotations E → (∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) →
    Named P n →
    Action.NameDims n → LatticeDag.Xi.PlusName n → AxialName n → ShortDistanceFrame freeM P → Action.HalfMultiplet P :=
  fun h l B m d p a f => halfMultiplet h l B m d p (quarterAxial a) f

end SplitHalf
#print axioms SplitHalf.halfMultiplet
#print axioms SplitHalf.quarterAxial
