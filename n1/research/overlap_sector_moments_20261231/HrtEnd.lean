import HrtTargets
import HrtReturn
import DmtEnd

/-!
# The strict and regulated coupling intervals from mixture limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorMoments

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

open Recon.Quarter


theorem moment_interval : MomentIntervalClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  apply FrameRotation.quarter_interval lat hK S h0 hI form h cond
  intro δ mem hQ p c hp hc ch lower
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,q,u⟩ := rest δ mem hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have a := restore_inputs (choice_of_massless e (ch.sub hp' hc')) (ex.grid b) ren li q
    u.contact u.massComparison u.toMomentInputs
  exact ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,q,a,u.massComparison,u.contact⟩

theorem moment_massless : MomentZeroClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  apply FrameRotation.quarter_massless lat hK S h0 hI form h cond
  intro δ mem hQ p c hp hc ch lower
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,q,m,u⟩ := rest δ mem hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have a := restore_inputs (choice_of_massless e (ch.sub hp' hc')) (ex.grid b) ren li q
    (m.contact u.contactZero) m.massComparison u.toMomentInputs
  exact ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,q,m,a,u.contactZero⟩

#print axioms SectorMoments.moment_interval
#print axioms SectorMoments.moment_massless
end SectorMoments
