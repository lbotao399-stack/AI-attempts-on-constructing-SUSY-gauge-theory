import ActualOldReversePhysicalOwnerGeometryValues432
import OriginalActualTypedSeedGeometry851
import OriginalActualGeneratedAncillaryQueryCounts851

/-! Actual selected reverse frozen Haar roster, not arbitrary
fine links or a sample of raw U. Every frozen physical stored
link is in the native generated H500 owner union; its base
representative is within 10r+1 from true seed endpoint.
One true count and one sg^-1 per frozen physical link.
Source-only. -/
namespace XuGap.ActualOldReversePhysicalOwnerGeometryValues432
open ActualGeneratedSeedGeometry851 ActualGeneratedAffineMask851
  ActualTypedSeedBall851 ActualSeedOwnerCardinality851
  ActualGeneratedAncillaryQueryCounts851 ActualGeneratedOwnerModulus851
  NativeSchwartz ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed:Type}[Fintype Seed]

def actualOldReverseFrozenRoster432(sites:Seed→Finset (NativeSite m))(r:ℝ)(L:ℕ)
    (tree:Link n→Bool):Finset (Link n):=
  Finset.univ.filter (fun e=>actualFrozenLink sites L r tree e=true)

theorem actualOldReverseFrozenRosterCovered432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)(L:ℕ)(hn:n=L*m)
    (tree:Link n→Bool)(e:Link n)
    (he:e∈actualOldReverseFrozenRoster432 sites r L tree):
    ∃ s,nativeCenteredParent (m:=m) L e.1∈originalFullSeedHalo851 sites r s:=by
  classical
  have hh:actualFrozenLink sites L r tree e=true:=(Finset.mem_filter.mp he).2
  unfold actualFrozenLink at hh
  simp only [decide_eq_true_eq] at hh
  obtain ⟨_,s,y,hy,hend⟩:=hh
  refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,?_⟩⟩
  rcases hend with hbase|hhead
  · linarith
  · have hstep:=parentAdvanceNear (m:=m) L hn e.1 e.2
    have hd:dist (nativeCenteredParent (m:=m) L e.1)
        (nativeCenteredParent (m:=m) L (advance e.1 e.2))≤1:=by
      change (ActualNativeFaceSelectorBall851.nativeSupDist
        (nativeCenteredParent (m:=m) L e.1)
        (nativeCenteredParent (m:=m) L (advance e.1 e.2)):ℝ)≤1
      exact_mod_cast hstep
    linarith [dist_triangle (nativeCenteredParent (m:=m) L e.1)
      (nativeCenteredParent (m:=m) L (advance e.1 e.2)) y]

theorem actualOldReverseFrozenRosterCount432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (b Ninc L:ℕ)(hL:0<L)(hn:n=L*m)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤Ninc)(tree:Link n→Bool):
    (generatedFrozenRows sites r C0 (actualOldReverseFrozenRoster432 sites r L tree)
      (fun e=>nativeCenteredParent (m:=m) L e.1)).card≤
      L^4*4*(Ninc*(2*b+1)^4*nativeOwnerCount sites r C0):=
  actualGeneratedFrozenCount sites r C0 b Ninc L hL hn hb hi
    (actualOldReverseFrozenRoster432 sites r L tree)
end
end XuGap.ActualOldReversePhysicalOwnerGeometryValues432
