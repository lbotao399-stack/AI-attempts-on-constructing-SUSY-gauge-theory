import QtfRestore
import QtfTargets
import FstEnd

/-!
# Quarter turns, measured scalar shift and the two terminal interval statements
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

theorem quarter_interval : QuarterIntervalClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  apply shifted_interval lat hK S h0 hI form h cond
  intro δ mem hQ p c hp hc ch lower
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,q,u⟩ := rest δ mem hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have a := restore (choice_of_massless e (ch.sub hp' hc')) (ex.grid b) ren li q
    u.contact u.massComparison u.toTurnInputs
  exact ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,a,u.massComparison,u.contact⟩

theorem quarter_massless : QuarterZeroClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  apply shifted_massless lat hK S h0 hI form h cond
  intro δ mem hQ p c hp hc ch lower
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,q,m,u⟩ := rest δ mem hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have a := restore (choice_of_massless e (ch.sub hp' hc')) (ex.grid b) ren li q
    (m.contact u.contactZero) m.massComparison u.toTurnInputs
  exact ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,m,a,u.contactZero⟩

#print axioms FrameRotation.quarter_interval
#print axioms FrameRotation.quarter_massless
end FrameRotation
