import LfiComparison

/-!
# Regulated and strictly massless interval reductions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

theorem pass_trim (a : DataClaim) : JetTrimClaim := by
  intro P op D X n o v g r l c m h
  exact without_mixture_scaling v g r l c m (a.1.mp h)

theorem pass_interval (a : DataClaim) : JetIntervalClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  apply sector_interval lat hK S h0 hI form h cond
  intro δ mem hQ p c hp hc ch lower
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,t⟩ := rest δ mem hQ p c hp hc ch lower
  exact ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,a.2.1.mp t⟩

theorem pass_zero (a : DataClaim) : JetZeroClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  apply zero_sector_interval lat hK S h0 hI form h cond
  intro δ mem hQ p c hp hc ch lower
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,m,t⟩ := rest δ mem hQ p c hp hc ch lower
  exact ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,ren,li,m,a.2.2.mp t⟩

#print axioms LinearJets.pass_trim
#print axioms LinearJets.pass_interval
#print axioms LinearJets.pass_zero
end LinearJets
