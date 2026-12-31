import LatticeCharacter.Selected

/-! Give the original programme a common character independent of the limiting theory. -/

noncomputable section

open Filter Topology Set Function
open GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords
namespace LatticeCharacter

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
  {G : Selection P.R → Points} {t : Selection P.R → Mixture}

theorem previous (h : CharacterOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    FrameRotations.StagedOpen P op D X n o :=
  { h.toCharacterData with
    latticeCharge := fun G t a => ⟨lQuarter, charge_at h g ren choice li q G t a⟩
    massComparison := h.massComparison
    contact := h.contact }

theorem on_programme (h : CharacterOpen P op D X n o) (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    LatticeGap.Existence :=
  FrameRotations.on_programme (previous h g ren choice li q) g ren choice li q

end LatticeCharacter

#print axioms LatticeCharacter.previous
#print axioms LatticeCharacter.on_programme
