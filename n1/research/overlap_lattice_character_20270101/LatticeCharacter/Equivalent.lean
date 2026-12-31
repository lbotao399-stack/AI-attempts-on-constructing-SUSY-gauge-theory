import LatticeCharacter.Realizations

/-! Recover a common charge from one realization carrying the specified quarter turn. This does not equate the existence of an arbitrary character with the use of this one. -/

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

def Witness (P : Programme) (op : Selection P.R → Moves) (X : Xi.Auxiliary P) (n : Names)
    (o : Ordered.Fields P) : Prop :=
  ∃ G t, Theories P op n o G t ∧ RingSplit.IsCharge (auxOf X t) ⟨opsOf op, G⟩ n lQuarter

theorem recover (h : FrameRotations.StagedOpen P op D X n o)
    (g : Grid D) (ren : OneMap.Renorm X D) (w : Witness P op X n o) :
    CharacterOpen P op D X n o := by
  obtain ⟨G,t,_,a⟩ := w
  have wi : Invariant X lQuarter := a.words
  have zero := (FrameRotations.assemble h g ren).zero
  exact { h.toStagedData with
    chargeTwo := (invariant_ordered ren h.contact.zero h.manyFields zero).mp wi
    massComparison := h.massComparison
    contact := h.contact }

theorem programme_iff (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n) :
    CharacterOpen P op D X n o ↔ FrameRotations.StagedOpen P op D X n o ∧ Witness P op X n o := by
  constructor
  · intro h
    obtain ⟨G,t,a⟩ := realizations h g ren choice li q
    exact ⟨previous h g ren choice li q,G,t,a,charge_at h g ren choice li q G t a⟩
  · exact fun h => recover h.1 g ren h.2

theorem zero_iff (g : Grid D) (ren : OneMap.Renorm X D)
    (choice : Energy.Choice P.tr) (li : ListConditions n) (q : Recon.Quarter.QuarterConditions P.R n)
    (m : Massless P D o) :
    CharacterZero P op D X n o ↔ FrameRotations.StagedZero P op D X n o ∧ Witness P op X n o := by
  constructor
  · intro h
    have d := (programme_iff g ren choice li q).mp (h.on_zero m)
    exact ⟨{ d.1.toStagedData with contactZero := h.contactZero },d.2⟩
  · rintro ⟨h,w⟩
    have d := recover (h.on_zero m) g ren w
    exact { d.toCharacterData with contactZero := h.contactZero }

end LatticeCharacter

#print axioms LatticeCharacter.recover
#print axioms LatticeCharacter.programme_iff
#print axioms LatticeCharacter.zero_iff
