import ChargeSquare.Inputs
import LatticeOpen.Massless

/-! Adapted from LatticeOpen.Final. These word and point constructions use no assertion on the square. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem OpenRest.kernel (h : OpenRest P op D X n o) (g : BoundsSplit.Grid D) (renorm : OneMap.Renorm X D) (choice : Energy.Choice P.tr) (box : Energy.BoxFlux P n) : OrderedKernel P :=
  have b := bounds_of_ordered renorm ⟨g, LatticeMove.gridTranslation_raw D g⟩ h.contact h.filledCells h.reflectionPositive h.massComparison
  have near := near_of_ordered renorm h.contact h.manyFields h.massComparison
  Recon.orderedKernel b (seamTranslation_of_raw g (LatticeMove.seamTranslation_raw D g) renorm.shift.translation) (Recon.latticeTranslation P.R) (wordRotation_of_ordered near (h.wordRotation choice box))

theorem OpenRest.lattice (h : OpenRest P op D X n o) (g : BoundsSplit.Grid D) (renorm : OneMap.Renorm X D) (list : ListConditions n) : SmallLattice P op D X n o where
  renorm := renorm
  list := list
  translation := LatticeMove.gridTranslation_raw D g
  contact := h.contact
  filled := h.filledCells
  reflection := h.reflectionPositive
  many := h.manyFields
  mass := h.massComparison
  seam := LatticeMove.seamTranslation_raw D g
  mesh := Recon.latticeTranslation P.R
  rotation := h.wordRotation
  kernel := h.kernel g renorm
  flux := h.fluxFormula
  ward := h.wardBeside
  pair := h.twistedPair
  periodic := h.periodicEstimate
  shift := Recon.torusTranslation X

theorem OpenRest.points (h : OpenRest P op D X n o) (choice : Energy.Choice P.tr) (g : BoundsSplit.Grid D) (l : SmallLattice P op D X n o)
    (q : Recon.Quarter.QuarterConditions P.R n) (G : Selection P.R → Points) (w : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (s : SmoothPoints (P := P) ⟨opsOf op, G⟩) : SmallPoints P ⟨opsOf op, G⟩ n := by
  have a : LatticeOpen.Words P op o G := ⟨w, s⟩
  exact
    { labels := fun c b => Recon.Quarter.labels_of_quarter choice g l w s (h.latticeRotations G a c b q.maps), der := h.derivatives G a, chess := Board.chessboard P _ }

end ChargeSquare

#print axioms ChargeSquare.OpenRest.kernel
#print axioms ChargeSquare.OpenRest.lattice
#print axioms ChargeSquare.OpenRest.points
