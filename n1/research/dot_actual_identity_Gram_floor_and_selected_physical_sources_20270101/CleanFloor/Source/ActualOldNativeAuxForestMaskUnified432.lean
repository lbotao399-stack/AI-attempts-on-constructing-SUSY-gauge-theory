import ActualOldNativeScheduledRawSixCarryCanonicalHeld432

/-! Original forest record and selected stored-link mask, using the exact
same original centered root and raw-local ordered route as the native
held six-row theorem. The record and mask formulas are the original
ActualAuxiliaryForestPaths432Minimal and
B7ActualOldOneForestSelectedPhysicalChart432, kept in this compatible
source slice.  If an installed source uses this very sampled forest,
its measured mask is therefore exactly the canonical raw mask. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
structure ActualAuxiliaryForestPaths (n:ℕ) [NeZero n] where
  root:Site n→Site n
  route:Site n→List Step
  endpoint:∀x,endSigned (root x) (route x)=x
  rootPath : ∀ x, root x = x → route x = []
  bound:ℕ
  length_bound:∀x,(route x).length≤bound

def actualOldNativeAuxiliaryForest432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder):ActualAuxiliaryForestPaths n where
  root:=actualOldNativeCenteredRoot432 L hL hn
  route:=actualOldNativeRawLocalTreeRoute432 L tag
  endpoint:=actualOldNativeRawLocalTreeRouteEnd432 L hL hn tag
  rootPath:=by
    intro x hx
    rw [←hx]
    unfold actualOldNativeCenteredRoot432
    exact actualOldNativeRawLocalRouteAtFineCenter432 L hL hn tag (physicalParent L x)
  bound:=4*(L-1)
  length_bound:=actualOldNativeRawLocalTreeRouteLen432 L hL tag

def actualOldOrdinaryForestTreeLinks432 (F:ActualAuxiliaryForestPaths n):
    Finset (Link n):=
  Finset.univ.biUnion (fun x=>(actualRouteReads (F.root x) (F.route x)).toFinset)

def actualOldOrdinaryForestTreeMask432 (F:ActualAuxiliaryForestPaths n)
    (e:Link n):Bool:=by
  classical exact decide (e∈actualOldOrdinaryForestTreeLinks432 F)

theorem actualOldOrdinaryForestTreeMask_iff432 (F:ActualAuxiliaryForestPaths n)
    (e:Link n):
    actualOldOrdinaryForestTreeMask432 F e=true↔
      ∃x:Site n,e∈actualRouteReads (F.root x) (F.route x):=by
  classical simp [actualOldOrdinaryForestTreeMask432,actualOldOrdinaryForestTreeLinks432]

theorem actualOldNativeAuxForestMaskSameRoot432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder):
    actualOldOrdinaryForestTreeMask432 (actualOldNativeAuxiliaryForest432 L hL hn tag)=
      actualOldNativeRawLocalTreeMask432 L hL hn tag:=by
  classical
  funext e
  have hiff:actualOldOrdinaryForestTreeMask432 (actualOldNativeAuxiliaryForest432 L hL hn tag) e=true ↔
      actualOldNativeRawLocalTreeMask432 L hL hn tag e=true:=by
    rw [actualOldOrdinaryForestTreeMask_iff432]
    simp [actualOldNativeAuxiliaryForest432,actualOldNativeRawLocalTreeMask432]
  cases h1:actualOldOrdinaryForestTreeMask432 (actualOldNativeAuxiliaryForest432 L hL hn tag) e <;>
    cases h2:actualOldNativeRawLocalTreeMask432 L hL hn tag e <;> simp_all

theorem actualOldNativeInstalledForestMaskSameRoot432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(F:ActualAuxiliaryForestPaths n)
    (hF:F=actualOldNativeAuxiliaryForest432 L hL hn tag):
    actualOldOrdinaryForestTreeMask432 F=actualOldNativeRawLocalTreeMask432 L hL hn tag:=by
  rw [hF,actualOldNativeAuxForestMaskSameRoot432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAuxForestMaskSameRoot432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledForestMaskSameRoot432
