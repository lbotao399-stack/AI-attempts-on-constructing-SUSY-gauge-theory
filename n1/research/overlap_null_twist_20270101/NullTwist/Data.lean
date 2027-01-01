import NullTwist.System

/-! Preserve every field of the original character package. Mass comparison and both contact estimates use the prescribed scalar on each side. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

open LatticeOpen LatticeDag.Construct LatticeDag.Split
open LatticeDag.NameList
variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
    {n : Names} {o v : Ordered.Fields P} {X : LatticeGap.Xi.Auxiliary P}

theorem Preserves.data (e : Preserves v o) (h : CharacterData P op D X n o) :
    CharacterData P op D X n v where
  manyFields := e.many h.manyFields
  reflectionPositive := e.reflection h.reflectionPositive
  derivatives G a := h.derivatives G (e.words a)
  wordRotation a b := e.rotation (h.wordRotation a b)
  latticeRotations G a := h.latticeRotations G (e.words a)
  fluxFormula := h.fluxFormula
  sectorFreeLimit G t a := h.sectorFreeLimit G t (e.models a)
  stagedFrame G t a := h.stagedFrame G t (e.models a)
  charged G t a := h.charged G t (e.models a)
  expansionBound G t a := h.expansionBound G t (e.models a)
  wardBeside := e.ward h.wardBeside
  stressWard G t a := h.stressWard G t (e.models a)
  measuredLaw G t a := h.measuredLaw G t (e.models a)
  chargeTwo := e.test h.chargeTwo
  signal := h.signal
  periodicEstimate := h.periodicEstimate
  nullOnP G t a := h.nullOnP G t (e.models a)
  sameExpansion G t a := h.sameExpansion G t (e.models a)

theorem Preserves.contact (e : Preserves v o) (h : FixedWords.ContactN D o) :
    FixedWords.ContactN D v where
  massive := by
    unfold ContactIsLowerN
    rw [e.scalar,e.mass.ordered]
    exact h.massive
  zero := by
    unfold ContactIsLowerN
    rw [e.scalar0,e.zero.zero.ordered]
    exact h.zero

theorem Preserves.open_data (e : Preserves v o) (h : CharacterOpen P op D X n o) :
    CharacterOpen P op D X n v where
  toCharacterData := e.data h.toCharacterData
  contact := e.contact h.contact
  massComparison := by
    have a := h.massComparison
    simp only [MassComparisonO,Ordered.Fields.notes,Ordered.swap,e.scalar0,
      e.scalar,e.mass.ordered,e.zero.zero.ordered] at a ⊢
    exact a

theorem Preserves.massless (e : Preserves v o) (h : CharacterZero P op D X n o) :
    CharacterZero P op D X n v where
  toCharacterData := e.data h.toCharacterData
  contactZero := by
    unfold ContactIsLowerN
    rw [e.scalar0,e.zero.zero.ordered]
    exact h.contactZero

end NullTwist

#print axioms NullTwist.Preserves.data
#print axioms NullTwist.Preserves.contact
#print axioms NullTwist.Preserves.open_data
#print axioms NullTwist.Preserves.massless
