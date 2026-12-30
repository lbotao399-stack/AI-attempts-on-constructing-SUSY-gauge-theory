import SglDynamics
import SglResolution

/-!
# A single central resolution in one selected limit of the explicit family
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

theorem construct : ConstructClaim := by
  intro P op D X n o choice g d
  have l := small_lattice g d
  obtain ⟨s,G,sw,un,k⟩ := ordered_data (lattice_data choice g l)
  refine ⟨s,G,sw,un,?_⟩
  intro p
  obtain ⟨f,u,_⟩ := k p
  obtain ⟨t,c,m,a⟩ := choose_models l sw p.1 f
  refine ⟨t,c,m,a,?_⟩
  intro h
  have f' : LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ :=
    ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
  obtain ⟨e,w⟩ := obtain_dynamics (P := withLimit P t) choice g (l.withLimit t)
    sw.1 ⟨p.1.full_turn,p.1.reflected⟩ f' c m a h
  exact endpoint f' u c e w

theorem single : SingleClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  obtain ⟨B,w,a⟩ := Energy.familyLeaves_of_core S h0 hI
    (h.core lat hK form Recon.partitionHolomorphic) family_closed.flux family_closed.moment
    family_closed.analysis
  obtain ⟨δ,hδ,hQ,p,hp,ch,lower⟩ := Energy.choice_of_leaves a cond
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,d,r⟩ :=
    rest δ hδ hQ p B.c hp B.mono ch (w ▸ lower)
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp B.mono).sub hp' hc')
  obtain ⟨_,G,sw,_,k⟩ := construct (choice_of_massless e (ch.sub hp' hc')) (ex.grid b) d
  obtain ⟨t,c,m,u,v⟩ := k (r.points G sw)
  obtain ⟨h',q⟩ := r.tests G sw t c m u
  exact (v h').2.2.2.2.2.2 q

#print axioms SourcedLimits.construct
#print axioms SourcedLimits.single
end SourcedLimits
