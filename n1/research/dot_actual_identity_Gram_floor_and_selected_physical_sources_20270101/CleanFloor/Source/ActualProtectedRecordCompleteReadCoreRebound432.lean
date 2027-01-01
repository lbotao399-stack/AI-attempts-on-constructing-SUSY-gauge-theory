import ActualProtectedRecordRootedLinearCore432
import ActualFirstRootedBondLinearBoundRebound432

noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]
def actualFrameAllOrderTestReads (root:Site n)(lift:I→LiftVector):Finset (Link n):=
  actualAllOrderPreliminaryReads root lift∪actualAllOrderPairReads root lift

theorem actualAllOrderPairLinkMem (root:Site n)(lift:I→LiftVector)
    (x u:I)(π:FrameOrder)(l:Link n)
    (hl:l∈actualRouteReads (endSigned root (canonicalRoute (lift x)))
        (actualOrderedLiftRoute π (lift u-lift x))):
    l∈actualFrameAllOrderTestReads root lift:=by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨π,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩⟩⟩)


def actualFirstProtectedCompleteMidReads432
    (rootL rootR:Site n)(lift:I→LiftVector)(L J:ℕ)(axis:Fin 4):Finset (Link n):=
  (actualFrameAllOrderTestReads rootL lift∪actualFrameAllOrderTestReads rootR lift)∪
    (Finset.univ.biUnion (fun d:ActualFirstVariableOffsetChoice L J=>
      (actualRouteReads (endSigned rootL
        (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis))).toFinset))
end Step17Source.Occupied.HardTwo
