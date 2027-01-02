import ActualOldFramePathEntrySmooth432
import ActualProtectedRecordGeometryCore432

/-! Exact original declaration subsection from ActualOldProtectedRootedFrameGauge432, coimport-safe with literal raw compact graph. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstProtectedRootFrameMatrix432
    (Ubar:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):Mat2:=
  actualFrameExp (fun c=>-z (r0,c))*
    actualFrameExp (fun c=>z (x,c))*
    actualFramePathMatrix Ubar a root (actualOrderedLiftRoute σ (lift x))

def actualFirstProtectedRootFrameInverse432
    (Ubar:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):Mat2:=
  actualFramePathMatrix Ubar a (endSigned root (actualOrderedLiftRoute σ (lift x)))
      (reverseGaugeRoute (actualOrderedLiftRoute σ (lift x)))*
    actualFrameExp (fun c=>-z (x,c))*
    actualFrameExp (fun c=>z (r0,c))


end
end Step17Source.Occupied.HardTwo
