import FaeRead
import FaeChoice
import FaeFamily

/-!
# Conditional FinalAE with residual masses on one coupling family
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

theorem thinning_twice {P : Trajectory → Prop} {t : Trajectory}
    (h : Thinning (Thinning P) t) : Thinning P t := by
  obtain ⟨p,c,hp,hc,p',c',hp',hc',v⟩ := h
  exact ⟨p ∘ p',c ∘ c',hp.comp hp',hc.comp hc',v⟩

theorem almost_every : EveryClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  obtain ⟨B,w,a⟩ := Energy.familyLeaves_of_core S h0 hI
    (h.core lat hK form Recon.partitionHolomorphic) family_closed.flux family_closed.moment
    family_closed.analysis
  apply family_ae
  filter_upwards [choice_almost_everywhere a,ae_all_iff.mpr cond,
    ae_restrict_mem measurableSet_Icc] with δ hδ hQ mem
  obtain ⟨p,hp,ch,lower⟩ := hδ
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,d,r⟩ :=
    rest δ mem hQ p B.c hp B.mono ch (w ▸ lower)
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp B.mono).sub hp' hc')
  have u := from_readouts (choice_of_massless e (ch.sub hp' hc')) (ex.grid b) d r
  apply thinning_twice
  refine ⟨p ∘ p',B.c ∘ c',hp.comp hp',B.mono.comp hc',?_⟩
  exact (transport OnGrid _).mpr ⟨P.tr,e,u⟩

#print axioms SourcedLimits.thinning_twice
#print axioms SourcedLimits.almost_every
end SourcedLimits
