import FixedWords.Theory
import FixedWords.Periodic
import FixedWords.Ward

/-! The same mass-zero comparison and the same periodic denominator enter the magnetic branch. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open GoT.Theory LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

  {G : Selection P.R → Points} {t : Selection P.R → Mixture}

theorem magnetic (h : OpenRest P op D X n o) (b : Comparisons P D X o)
    (geo : Geometry P op o G) (a : Theories P op n o G t)
    (w : Readings (withLimit P t) ⟨opsOf op, G⟩) :
    XiLeaves (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) := by
  have f := geo.facts_at t
  have m : Xi.MassZero (auxOf X t) := b.zero
  have null := h.nullOnP G t a
  have der := Recon.periodicDerivative_of null f Recon.closedLeaves a.chosen
  have np := Recon.nullInP_of null f Recon.closedLeaves a.chosen w.words m
  have p : PeriodicEstimate (auxOf X t) := h.periodicEstimate
  exact ⟨h.twistedPair, periodicBound p, periodic_fixed (P := withLimit P t) (X := auxOf X t) b.basis p,
    periodicLocal p (Recon.torusTranslation _) der, np, h.sameExpansion G t a⟩

end FixedWords

#print axioms FixedWords.magnetic
