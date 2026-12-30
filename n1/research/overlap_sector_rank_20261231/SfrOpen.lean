import SfrLattice

/-!
# The reconstruction through dynamics precedes the null-field test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open LatticeDag.Construct

theorem without_mixture_scaling : TrimClaim := by
  intro P op D X n o choice g r m c a h
  have l := sector_lattice g r m c a h
  obtain ⟨sel,G,w,f⟩ := facts_before_scaling choice g l h
  have rot := h.rotationsOnLabels G w choice (box_flux g l)
  obtain ⟨t,b,v,u⟩ := choose_models l ⟨w.words,w.smooth⟩ rot f
  have th : Theories P op n o G t := ⟨w,b,v,u⟩
  have k : LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ :=
    ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
  have fr := h.shortDistanceFrame G t th
  have sf := h.sectorFreeLimit G t th
  have act := LatticeOpen.chargesAct k Recon.closedLeaves b Recon.freeFacts fr
  have nc := LatticeOpen.square_of_frame (P := withLimit P t) (E := ⟨opsOf op,G⟩) k b v l.list.dims fr
  have e : Estimates (withLimit P t) ⟨opsOf op,G⟩ (auxOf X t) n (fieldsOf o t) :=
    ⟨h.periodicDerivative G t th,h.nullInP G t th,h.sameExpansion G t th,
      h.stressWard G t th,h.currentSpinHalf G t th,h.rSquareHalf G t th,h.halfMultiplet G t th,
      act,h.runningWitness G t th,h.latticeCharge G t th,fr,nc,
      h.expansionBound G t th⟩
  obtain ⟨z,y⟩ := obtain_dynamics (P := withLimit P t) choice g (l.withLimit t)
    w.words ⟨rot.full_turn,rot.reflected⟩ k b v u e
  have q : FieldEquations (withLimit P t) ⟨opsOf op,G⟩ := by
    rcases h.fieldEquations with q | q
    · exact q G w
    exact (field_equations_test (P := withLimit P t) sel k b z y fr sf).2.mpr q
  have all := all_sectors k b z y sf q
  exact ⟨sel,⟨G,t,th,all⟩,all_on_grid (P := withLimit P t) all⟩

#print axioms SourcedLimits.without_mixture_scaling
end SourcedLimits
