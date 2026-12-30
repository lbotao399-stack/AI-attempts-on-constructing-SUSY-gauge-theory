import AeoRead

/-!
# All selections and central resolutions satisfy the finite reports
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

theorem certify_all (choice : Energy.Choice P.tr) (g : Grid D)
    (l : SmallLattice P op D X n o) (h : OpenLeaves P op D X n o)
    (G : Selection P.R → Points) (t : Selection P.R → Mixture)
    (a : LatticeOpen.Theories P op n o G t) :
    Certified (withLimit P t) ⟨opsOf op,G⟩ := by
  have p := (h.points G a.words a.smooth).withLimit t
  have f := LatticeOpen.facts_of_words choice g l h.points a.words a.smooth
  have b : LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ :=
    ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
  have fl := freeLimit_of_level b.points b.der b.refl p.free
  have y := (h.after choice g l).limit G a.words a.smooth t a.chosen a.named a.supplied
  have e : Estimates (withLimit P t) ⟨opsOf op,G⟩ (auxOf X t) n (fieldsOf o t) :=
    ⟨y.loc,y.null,y.same,y.stress,y.spin,y.square,y.half,y.act,y.running,y.charge,
      y.frame,y.notClosed,y.expand⟩
  have r := p.labels choice (box_flux g (l.withLimit t))
  obtain ⟨z,d⟩ := obtain_dynamics (P := withLimit P t) choice g (l.withLimit t)
    a.words r b a.chosen a.named a.supplied e
  exact certify (endpoint b fl a.chosen z d) p.equations y.sectors

theorem native_certificates : OpenProgrammeClaim := by
  intro P op D X n o choice g r m h
  have l := h.lattice g r m
  obtain ⟨s,G,w,_,_⟩ := ordered_data (lattice_data choice g l)
  have f := LatticeOpen.facts_of_words choice g l h.points w.1 w.2
  have a := (h.points G w.1 w.2).labels choice (box_flux g l)
  obtain ⟨t,c,b,u⟩ := choose_models l w a f
  have k : LatticeOpen.Theories P op n o G t := ⟨⟨w.1,w.2⟩,c,b,u⟩
  have h' := certify_all choice g l h
  exact ⟨s,⟨G,t,k⟩,h',grid_of_certified (P := withLimit P t) (h' G t k)⟩

#print axioms SourcedLimits.certify_all
#print axioms SourcedLimits.native_certificates
end SourcedLimits
