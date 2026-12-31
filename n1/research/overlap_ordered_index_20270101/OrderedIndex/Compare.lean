import OrderedIndex.Inputs
import LatticeCharacter.Equivalent

/-! The two packets have the identical data. Neither direction changes the ordered fields, the trajectory, or a selector. -/

noncomputable section

open Filter Topology Set Function
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
open LatticeCharacter

open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords
namespace OrderedIndex

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem IndexOpen.character (a : IndexOpen P op D X n o) : CharacterOpen P op D X n o :=
  { a.toIndexData with
    chargeTwo := relative_iff.mp a.signedSource
    massComparison := a.massComparison
    contact := a.contact }

theorem IndexZero.character (a : IndexZero P op D X n o) : CharacterZero P op D X n o :=
  { a.toIndexData with
    chargeTwo := relative_iff.mp a.signedSource
    contactZero := a.contactZero }

theorem restore_open : IndexOpen P op D X n o ↔ CharacterOpen P op D X n o :=
  ⟨IndexOpen.character,fun h => { h.toCharacterData with
    signedSource := relative_iff.mpr h.chargeTwo
    massComparison := h.massComparison
    contact := h.contact }⟩

theorem restore_zero : IndexZero P op D X n o ↔ CharacterZero P op D X n o :=
  ⟨IndexZero.character,fun h => { h.toCharacterData with
    signedSource := relative_iff.mpr h.chargeTwo
    contactZero := h.contactZero }⟩

theorem from_realization (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    IndexOpen P op D X n o ↔ FrameRotations.StagedOpen P op D X n o ∧ Witness P op X n o :=
  restore_open.trans (programme_iff g ren choice li q)

theorem from_realization_zero (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n)
    (m : Massless P D o) :
    IndexZero P op D X n o ↔ FrameRotations.StagedZero P op D X n o ∧ Witness P op X n o :=
  restore_zero.trans (zero_iff g ren choice li q m)

end OrderedIndex

#print axioms OrderedIndex.IndexOpen.character
#print axioms OrderedIndex.IndexZero.character
#print axioms OrderedIndex.restore_open
#print axioms OrderedIndex.restore_zero
#print axioms OrderedIndex.from_realization
#print axioms OrderedIndex.from_realization_zero
