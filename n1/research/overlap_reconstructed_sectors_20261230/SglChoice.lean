import SglClaim
import FamEnd

/-!
# Select the limit models before using any of the sector hypotheses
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

open LatticeGap.Xi LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
  {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem box_flux (g : Grid D) (l : SmallLattice P op D X n o) : Energy.BoxFlux P n :=
  Energy.boxFlux_of_formula (bounds_of_ordered l.renorm ⟨g,l.translation⟩ l.contact
    l.filled l.reflection l.mass) (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)

theorem lattice_data (choice : Energy.Choice P.tr) (g : Grid D) (l : SmallLattice P op D X n o) :
    OrderedData P op D X o :=
  ⟨g,l.renorm,l.contact,l.filled,l.reflection,l.many,l.mass,l.rotation choice (box_flux g l),
    l.kernel choice (box_flux g l)⟩

theorem choose_models (l : SmallLattice P op D X n o)
    {G : Selection P.R → Points} (sw : Recognized P op o G)
    (r : RotationsOnLabels (euclidean (P := P) op G)) (f : LatticeFacts P (euclidean (P := P) op G)) :
    ∃ t : Selection P.R → Mixture, Chosen (withLimit P t) ⟨opsOf op,G⟩ ∧
      Named (withLimit P t) n ∧ Action.Supplied (withLimit P t) := by
  have b : ∀ s : Selection P.R, ∃ M, Built s.S (G s) (opsOf op s) M := fun s =>
    Recon.built _ _ _ ⟨f.points s,f.trans s,f.rot s,f.der s,f.refl s,f.bound s⟩
  exact exists_limits (E := euclidean (P := P) op G) b (fun _ => rfl) r.full_turn
    l.list.mirror (Ordered.descends_of_half sw.1 f b l.ward)

#print axioms SourcedLimits.box_flux
#print axioms SourcedLimits.lattice_data
#print axioms SourcedLimits.choose_models
end SourcedLimits
