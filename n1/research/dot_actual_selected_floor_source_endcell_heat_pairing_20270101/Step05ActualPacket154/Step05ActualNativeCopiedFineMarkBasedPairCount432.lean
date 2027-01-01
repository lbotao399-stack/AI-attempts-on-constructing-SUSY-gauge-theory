import Step05ActualNativeCopiedFineMarkReadCount432
import Step05ActualNativeBasedPairDescriptors432

/-! Projection from the exact original complete based-pair descriptor
word onto its three original physical stored-read lists. The external
crossing cap and inner marked multiplicity apply to these same lists,
not to any new compressed or deduplicated route. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
open XuGap.ActualReplicaParent851 XuGap.ActualPhysicalFlatSymbolEntry851
variable {n:ℕ}[NeZero n]
variable {I:Type}[Fintype I]

def rawTopNativeBasedPairStoredReads432(W:ActualFramePairRoutes n I FrameOrder)(x u:I)(o:FrameOrder):List (Link n):=
  actualRouteReads W.root (W.preliminary x)++actualRouteReads (W.site x) (W.pair x u o)++
  actualRouteReads (endSigned W.root (W.preliminary u)) (reverseGaugeRoute (W.preliminary u))

theorem rawTopNativeBasedPairDescriptorStoredReads432(W:ActualFramePairRoutes n I FrameOrder)(x u:I)(o:FrameOrder):
    (rawTopNativeBasedPairDescriptors432 W x u o).map Prod.fst=rawTopNativeBasedPairStoredReads432 W x u o:=by
  simp only [rawTopNativeBasedPairDescriptors432,rawTopNativeBasedPairStoredReads432,List.map_append,rawTopNativeDescriptorActualReadProjection432]

theorem rawTopNativeBasedPairCopiedFineMarkCount432(W:ActualFramePairRoutes n I FrameOrder)(x u:I)(o:FrameOrder)
    (L:ℕ)(e:Link n)(C:ℕ)
    (hCross:(rawTopNativeBasedPairStoredReads432 W x u o).countP (fun f=>decide (crosses L f.1 f.2))≤C)
    (hHit:(rawTopNativeBasedPairStoredReads432 W x u o).countP (fun f=>decide (f=e))≤3):
    (rawTopNativeCopiedFineMarkDescriptors432 L e (rawTopNativeBasedPairDescriptors432 W x u o)).length≤C+3:=by
  have h:=rawTopNativeCopiedFineMarkLength432 L e (rawTopNativeBasedPairDescriptors432 W x u o)
  rw [←rawTopNativeBasedPairDescriptorStoredReads432 W x u o] at hCross hHit
  simp only [List.countP_map,Function.comp_def] at hCross hHit
  exact h.trans (Nat.add_le_add hCross hHit)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeBasedPairDescriptorStoredReads432
#print axioms Step17Source.Occupied.Marked.rawTopNativeBasedPairCopiedFineMarkCount432
