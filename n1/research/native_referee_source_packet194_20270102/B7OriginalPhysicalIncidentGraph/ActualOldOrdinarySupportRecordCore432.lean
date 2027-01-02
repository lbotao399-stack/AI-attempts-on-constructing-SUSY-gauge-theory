import OriginalActualGeneratedSeedGeometry851
import XuGap.OriginalMixedPackingComponents944
import OriginalActualNativeGroupedPathPrice851
import Mathlib.Tactic
/- Exact original ordinary support declaration prefix, import-only narrow rebind. -/
namespace XuGap.ActualOrdinaryProjectedComponentWindow851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
 ActualNativeGroupedPathPrice851 ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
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
variable {V:Type}(D:V→ActualOrdinaryDecoratedRead n m)(L:ℕ)
def actualOrdinaryProjectedComponents :=
  mixedPackingGraph944 (fun v=>ordinaryOutputCompleteSupport L (D v))
end
end XuGap.ActualOrdinaryProjectedComponentWindow851
#print axioms XuGap.ActualOrdinaryProjectedComponentWindow851.actualOrdinaryProjectedComponents
