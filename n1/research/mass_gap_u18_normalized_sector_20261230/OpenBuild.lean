import PhysicalSector.OpenData
import PhysicalSector.Construction

/-! Construction on the original quantifiers. In particular the limits
used in the frame, the sector estimate and the insertion are the same. -/
noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct
open LatticeOpen (Words Theories)
namespace PhysicalSector

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
    {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem Residual.words (h : Residual P op D X n o) (ren : OneMap.Renorm X D)
    (list : ListConditions n) : WordData P op D X n o :=
  ⟨ren, list, h.contact, h.reflectionPositive, h.manyFields, h.massComparison, h.wordRotation,
    h.fluxFormula, h.wardBeside, windows_of_twisted h.twistedPair, h.periodicEstimate⟩

theorem Reduced.points (h : Reduced P op D X n o) {G : Selection P.R → Points}
    (w : Words P op o G) : PointData P ⟨opsOf op, G⟩ n := by
  exact ⟨h.rotationsOnLabels G w, h.derivatives G w⟩

theorem Reduced.limit (h : Reduced P op D X n o) {G : Selection P.R → Points}
    {t : Selection P.R → Mixture} (a : Theories P op n o G t) :
    LimitData (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) n (fieldsOf o t) where
  loc := h.periodicDerivative G t a
  null := h.nullInP G t a
  same := h.sameExpansion G t a
  stress := h.stressWard G t a
  spin := h.currentSpinHalf G t a
  square := h.rSquareHalf G t a
  half := h.halfMultiplet G t a
  running := h.runningWitness G t a
  charge := h.latticeCharge G t a
  frame := h.shortDistanceFrame G t a
  expand := h.expansionBound G t a

theorem Residual.construct (h : Residual P op D X n o) (choice : Energy.Choice P.tr)
    (g : Grid D) (ren : OneMap.Renorm X D) (list : ListConditions n) :
    ∃ G t, Theories P op n o G t ∧
      Inputs (withLimit P t) ⟨opsOf op, G⟩ D (auxOf X t) n (fieldsOf o t) := by
  have l := h.words ren list
  obtain ⟨G, sw, sm, facts⟩ := functions_of_words choice g l h.filledCells
  have p := h.toReduced.points (G := G) ⟨sw, sm⟩
  have f := facts p
  obtain ⟨t, chosen, named, supplied⟩ := limits_of_words choice g l h.filledCells sw p f
  have a : Theories P op n o G t := ⟨⟨sw, sm⟩, chosen, named, supplied⟩
  exact ⟨G, t, a, inputs_of_facts (P := withLimit P t) choice g (l.withLimit t)
    h.filledCells sw (p.withLimit t) ⟨f.points, f.trans, f.rot, f.der, f.refl, f.bound⟩
    chosen named supplied (.inr (h.sectorFreeLimit G t a)) (h.toReduced.limit a)⟩

#print axioms PhysicalSector.Residual.words
#print axioms PhysicalSector.Reduced.points
#print axioms PhysicalSector.Reduced.limit
#print axioms PhysicalSector.Residual.construct
end PhysicalSector
