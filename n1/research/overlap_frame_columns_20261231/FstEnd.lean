import FstLists
import FstShift

/-!
# Scalar-shift estimates and fixed frame tests on both coupling intervals
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

theorem shifted_interval : ShiftIntervalClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  apply LinearJets.jet_interval lat hK S h0 (Recon.room h0 hI) form
    (h.strong lat hK h0 hI form) cond
  intro δ mem hQ p c hp hc ch lower
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,u⟩ := rest δ mem hQ p c hp hc ch lower
  exact ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,lists.2.1.mp u⟩

theorem shifted_massless : ShiftZeroClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  apply LinearJets.massless_interval lat hK S h0 (Recon.room h0 hI) form
    (h.strong lat hK h0 hI form) cond
  intro δ mem hQ p c hp hc ch lower
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,m,u⟩ := rest δ mem hQ p c hp hc ch lower
  exact ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,m,lists.2.2.mp u⟩

#print axioms FrameRotation.shifted_interval
#print axioms FrameRotation.shifted_massless
end FrameRotation
