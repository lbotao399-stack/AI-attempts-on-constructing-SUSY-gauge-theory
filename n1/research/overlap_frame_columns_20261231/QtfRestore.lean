import QtfPoint

/-!
# Recovering the current spin law without mixture scaling or field equations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

open Recon.Quarter

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem current_of_turns (choice : Energy.Choice P.tr) (g : Grid D)
    (l : SmallLattice P op D X n o) (q : QuarterConditions P.R n)
    (h : TurnInputs P op D X n o) {G t} (a : Theories P op n o G t) :
    CurrentSpinHalf (withLimit P t) := by
  have f := turn_facts choice g l q h a.toWords
  have k : LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ :=
    ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
  have d := h.latticeRotations G a.toWords choice (box_flux g l) q.maps
  have fr := (frame _).mp (h.fixedFrame G t a)
  exact spin_of_quarter (P := withLimit P t) (E := ⟨opsOf op,G⟩)
    k Recon.closedLeaves a.chosen a.named l.list.dims ⟨d.quarter,d.reflected⟩ q.current
    (h.halfMultiplet G t a) fr

theorem restore : RestoreClaim := by
  intro P op D X n o choice g r m q c a h
  have l := turn_lattice g r m c a h
  refine ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,
    h.wordRotation,?_,h.fluxFormula,h.sectorFreeLimit,h.fixedFrame,h.runningWitness,h.expansionBound,
    h.wardBeside,h.stressWard,fun _ _ => current_of_turns choice g l q h,h.rSquareHalf,
    h.halfMultiplet,h.latticeCharge,h.twistedPair,
    h.periodicEstimate,h.periodicDerivative,h.nullInP,h.sameExpansion⟩
  intro G w p b
  exact labels_of_quarter choice g l w.words w.smooth (h.latticeRotations G w p b q.maps)

theorem quarter_programme : TurnClaim := by
  intro P op D X n o v g r l q c m h
  exact programme v g r l c m (restore v g r l q c m h)

#print axioms FrameRotation.current_of_turns
#print axioms FrameRotation.restore
#print axioms FrameRotation.quarter_programme
end FrameRotation
