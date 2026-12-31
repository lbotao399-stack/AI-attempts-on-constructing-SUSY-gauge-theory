import OriginalActualGeneratedSeedGeometry851
import OriginalActualNativeGroupedPathPrice851
import XuGap.OriginalActualJoinedCovariance944
import Mathlib.Tactic

/-! Actual ORDINARY chronological support lives in OUTPUT sites. The
physical selected full fine-link/color bank is retained via preimage
of the actual centered periodic parent; all literal output-only
query support retained. This is the ordinary continuation of the
first compound hard-two projected geometry. Source only. -/
namespace XuGap.ActualOrdinaryProjectedComponentWindow851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
 ActualNativeGroupedPathPrice851 ActualGeneratedSeedGeometry851
 MagneticGrid Sprint19
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Actual numerical fine path endpoints before output projection.
Reverse occurrences use actual stored predecessor. -/
def ordinaryRouteSites (x:Site n)(p:List Step):Finset (Site n):=
  {x}∪((actualRouteReads x p).map (fun l:Link n=>{l.1,advance l.1 l.2})).foldr (·∪·) ∅

structure ActualOrdinaryDecoratedRead (n m:ℕ) where
  base:Finset (Site n)
  paths:List (Site n×List Step)
  slots:Finset (Site n)
  comparisonDeletedSlots:Finset (Site n)
  positiveTests:Finset (Site n)
  negativeTests:Finset (Site n)
  priorityReads:Finset (Site n)
  repairReads:Finset (Site n)
  tagLawReads:Finset (Site n)
  windowReads:Finset (Site n)
  frozenReads:Finset (Site n)
  outputSupport:Finset (NativeSite m)

def ordinaryFineCompleteSupport (D:ActualOrdinaryDecoratedRead n m):Finset (Site n):=
  D.base∪(D.paths.map (fun p=>ordinaryRouteSites p.1 p.2)).foldr (·∪·) ∅∪
    D.slots∪D.comparisonDeletedSlots∪D.positiveTests∪D.negativeTests∪
    D.priorityReads∪D.repairReads∪D.tagLawReads∪D.windowReads∪D.frozenReads

def ordinaryOutputCompleteSupport (L:ℕ)(D:ActualOrdinaryDecoratedRead n m):Finset (NativeSite m):=
  (ordinaryFineCompleteSupport D).image (nativeCenteredParent (m:=m) L)∪D.outputSupport

theorem ordinaryProjectedFineReadMem (L:ℕ)(D:ActualOrdinaryDecoratedRead n m)(x:Site n)
    (hx:x∈ordinaryFineCompleteSupport D):
    nativeCenteredParent (m:=m) L x∈ordinaryOutputCompleteSupport L D:=by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

variable {V C I R:Type}(D:V→ActualOrdinaryDecoratedRead n m)(L:ℕ)(p:V→C)
variable [Fintype R]

def actualOrdinaryProjectedComponents :=
  mixedPackingGraph944 (fun v=>ordinaryOutputCompleteSupport L (D v))

theorem actualOrdinarySharedOutputRead_join (i j:V)(x:NativeSite m)
    (hi:x∈ordinaryOutputCompleteSupport L (D i))
    (hj:x∈ordinaryOutputCompleteSupport L (D j)):
    (actualOrdinaryProjectedComponents D L).Reachable i j:=by
  by_cases h:i=j
  · subst j; exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    exact ⟨h,fun hd=>(Finset.disjoint_left.mp hd) hi hj⟩

abbrev OrdinaryFullCol (n:ℕ):=Link n×Fin 3

def actualOrdinaryComponentCoordinateSupport (c:C):Finset (OrdinaryFullCol n):=by
  classical
  exact Finset.univ.filter (fun g=>∃v,p v=c ∧
    nativeCenteredParent (m:=m) L g.1.1∈ordinaryOutputCompleteSupport L (D v))

theorem actualOrdinaryComponentCoordinateDisjoint
    (hp:∀v u,p v=p u↔(actualOrdinaryProjectedComponents D L).Reachable v u)
    {c d:C}(hne:c≠d):
    Disjoint (actualOrdinaryComponentCoordinateSupport D L p c)
      (actualOrdinaryComponentCoordinateSupport D L p d):=by
  classical
  rw [Finset.disjoint_left]
  intro g hc hd
  obtain ⟨v,hv,hvs⟩:=(Finset.mem_filter.mp hc).2
  obtain ⟨u,hu,hus⟩:=(Finset.mem_filter.mp hd).2
  exact hne (hv.symm.trans (((hp v u).mpr
    (actualOrdinarySharedOutputRead_join D L v u _ hvs hus)).trans hu))

def actualOrdinaryProjectedJoinedWindow (w:Windows I (OrdinaryFullCol n))(owner:I→V)
    (hp:∀v u,p v=p u↔(actualOrdinaryProjectedComponents D L).Reachable v u)
    (hW:∀i g,g∈w.patch i→g.1.1∈(D (owner i)).windowReads):
    OriginalJoinedWindowSupport944 w C where
  component i:=p (owner i)
  support:=actualOrdinaryComponentCoordinateSupport D L p
  window i:=by
    intro g hg
    classical
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,owner i,rfl,?_⟩
    exact ordinaryProjectedFineReadMem L _ g.1.1 (by simp [ordinaryFineCompleteSupport,hW i g hg])
  separated _ _ h:=actualOrdinaryComponentCoordinateDisjoint D L p hp h

theorem actualOrdinaryProjectedCovarianceNoCross (w:Windows I (OrdinaryFullCol n))
    (A:Rows (OrdinaryFullCol n) R)(owner:I→V)
    (hp:∀v u,p v=p u↔(actualOrdinaryProjectedComponents D L).Reachable v u)
    (hW:∀i g,g∈w.patch i→g.1.1∈(D (owner i)).windowReads)
    (i j:I)(hne:p (owner i)≠p (owner j)):w.cov A i j=0:=
  originalActualJoinedCovarianceZero944 w
    (actualOrdinaryProjectedJoinedWindow D L p w owner hp hW) A i j hne

end
end XuGap.ActualOrdinaryProjectedComponentWindow851
#print axioms XuGap.ActualOrdinaryProjectedComponentWindow851.ordinaryProjectedFineReadMem
#print axioms XuGap.ActualOrdinaryProjectedComponentWindow851.actualOrdinaryComponentCoordinateDisjoint
#print axioms XuGap.ActualOrdinaryProjectedComponentWindow851.actualOrdinaryProjectedCovarianceNoCross
