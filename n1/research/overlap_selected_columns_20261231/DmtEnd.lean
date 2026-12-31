import DmtTargets
import DmtChosen
import Recon.Compose.ScalarFamily
import DmtLegacy
import QtfEnd

/-!
# One successful selection on each admissible reconstruction suffices on the interval
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

open Recon.Quarter

open FrameRotation

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}


theorem test_interval : TestIntervalClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  have h'0 := h.strong lat hK h0 hI form
  obtain ⟨B,w,a⟩ := Energy.familyLeaves_of_core S h0 (Recon.room h0 hI)
    (h'0.core lat hK form Recon.partitionHolomorphic) family_closed.flux family_closed.moment
    family_closed.analysis
  apply family_ae
  filter_upwards [choice_almost_everywhere a,ae_all_iff.mpr cond,
    ae_restrict_mem measurableSet_Icc] with δ hδ hQ mem
  obtain ⟨p,hp,ch,lower⟩ := hδ
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,q,h'⟩ :=
    rest δ mem hQ p B.c hp B.mono ch (w ▸ lower)
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp B.mono).sub hp' hc')
  obtain ⟨_,s,u⟩ := measured (choice_of_massless e (ch.sub hp' hc'))
    (ex.grid b) ren li q h'.contact h'.massComparison h'.toTestedInputs
  have a' : massless (P.tr.sub s.p s.c s.hp s.hc) =
      massless ((fam.tr δ).sub ((p ∘ p') ∘ s.p) ((B.c ∘ c') ∘ s.c)
        ((hp.comp hp').comp s.hp) ((B.mono.comp hc').comp s.hc)) :=
    congrArg (fun t : Trajectory => t.sub s.p s.c s.hp s.hc) e
  exact ⟨_,_,(hp.comp hp').comp s.hp,(B.mono.comp hc').comp s.hc,_,a',u⟩

theorem test_massless : TestZeroClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  have h'0 := h.strong lat hK h0 hI form
  obtain ⟨B,w,a⟩ := Energy.familyLeaves_of_core S h0 (Recon.room h0 hI)
    (h'0.core lat hK form Recon.partitionHolomorphic) family_closed.flux family_closed.moment
    family_closed.analysis
  suffices y : StrictInterval (Energy.cut fam h0 (Recon.room h0 hI)) from ⟨y,(strict_interval y).2⟩
  unfold StrictInterval
  filter_upwards [choice_almost_everywhere a,ae_all_iff.mpr cond,
    ae_restrict_mem measurableSet_Icc] with δ hδ hQ mem
  obtain ⟨p,hp,ch,lower⟩ := hδ
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,q,m,zero⟩ :=
    rest δ mem hQ p B.c hp B.mono ch (w ▸ lower)
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp B.mono).sub hp' hc')
  obtain ⟨_,s,u⟩ := measured (choice_of_massless e (ch.sub hp' hc'))
    (ex.grid b) ren li q (m.contact zero.contactZero) m.massComparison zero.toTestedInputs
  have a' : massless (P.tr.sub s.p s.c s.hp s.hc) =
      massless ((fam.tr δ).sub ((p ∘ p') ∘ s.p) ((B.c ∘ c') ∘ s.c)
        ((hp.comp hp').comp s.hp) ((B.mono.comp hc').comp s.hc)) :=
    congrArg (fun t : Trajectory => t.sub s.p s.c s.hp s.hc) e
  have r : P.tr.sub s.p s.c s.hp s.hc = massless (P.tr.sub s.p s.c s.hp s.hc) :=
    trajectory_eq rfl (funext fun i => funext fun N => m.mass (s.p i) (s.c N))
  refine ⟨_,_,(hp.comp hp').comp s.hp,(B.mono.comp hc').comp s.hc,?_⟩
  exact (congrArg OnGrid (r.trans a')).mp u

#print axioms SectorTests.test_interval
#print axioms SectorTests.test_massless
end SectorTests
