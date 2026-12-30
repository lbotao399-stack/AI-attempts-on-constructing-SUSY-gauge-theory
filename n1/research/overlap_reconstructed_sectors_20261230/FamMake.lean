import FamClaim
import ClsNative
import QntEnd
import Board.Final
import LatticeMove.Grid
import LatticeMove.Seam
import Recon.Proof.ClusterPair

/-!
# Recover the translation laws, chessboard and small-cluster bounds before assembling the programme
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)

theorem small_lattice {P : Programme} {op D X n o} (g : Grid D) (h : LatticeInputs P op D X n o) :
    SmallLattice P op D X n o :=
  ⟨h.renorm,h.list,LatticeMove.gridTranslation_raw D g,h.contact,h.filled,h.reflection,h.many,
    h.mass,LatticeMove.seamTranslation_raw D g,Recon.latticeTranslation P.R,h.rotation,h.kernel,
    h.flux,h.ward,h.pair,h.periodic,Recon.torusTranslation X⟩

theorem programme (P : Programme) (op : Selection P.R → LatticeDag.Construct.Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P)
    (choice : Energy.Choice P.tr) (g : Grid D) (d : LatticeInputs P op D X n o) (after : AfterInputs P op X n o) :
    ∃ (t : Selection P.R → Mixture) (E : Euclid (withLimit P t)),
      ProgrammePart (withLimit P t) E D (auxOf X t) n (fieldsOf o t) := by
  have l := small_lattice g d
  obtain ⟨G, sw, sm, facts⟩ := LatticeDag.functions choice g l
  have a := after.points G sw sm
  have p : SmallPoints P ⟨opsOf op, G⟩ n :=
    ⟨a.labels,a.der,Board.chessboard _ _,a.free,a.equations⟩
  have f := facts p
  obtain ⟨t, chosen, named, supplied⟩ := LatticeDag.limits choice closed_part.closed g l sw p f
  have h := after.limit G sw sm t chosen named supplied
  have l' := l.withLimit t
  have f' : LatticeFacts (withLimit P t) ⟨opsOf op, G⟩ :=
    ⟨f.points, f.trans, f.rot, f.der, f.refl, f.bound⟩
  have w := Ordered.separatedWords_of_ordered
    (near_of_ordered l'.renorm l'.contact l'.many l'.mass)
    (show Ordered.SeparatedWordsO (withLimit P t) (fieldsOf o t).R ⟨opsOf op, G⟩ from sw)
  have sc := Recon.Cluster.smallCluster f' closed_part.closed chosen w h.expand
  have out := Recon.outerDecayHalf (P := withLimit P t) (E := ⟨opsOf op,G⟩)
    (R' := (fieldsOf o t).R) sw f' (built f' closed_part.closed chosen) (fun _ => rfl)
    (a.labels choice (Energy.boxFlux_of_formula
      (bounds_of_ordered l.renorm ⟨g,l.translation⟩ l.contact l.filled l.reflection l.mass)
      (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux))).full_turn
    named l'.list.mirror l'.list.odd l'.ward
  have t' : SmallLimit (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) n (fieldsOf o t) :=
    ⟨out,h.loc,h.null,h.same,h.stress,h.spin,h.square,h.half,h.act,sc,
      h.running,h.charge,h.frame,h.notClosed,h.expand,h.sectors⟩
  exact ⟨t, ⟨opsOf op,G⟩, part_of_facts (P := withLimit P t) choice closed_part small_closed
    g l' sw (p.withLimit t) f' chosen named supplied t'⟩

#print axioms ReconstructedSectors.small_lattice
#print axioms ReconstructedSectors.programme
end ReconstructedSectors
