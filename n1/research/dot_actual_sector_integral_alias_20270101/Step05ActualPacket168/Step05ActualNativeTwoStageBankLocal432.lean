import Step05ActualNativeTwoStageWordLocal432
import Step05ActualNativeTwoStageBasedPairRead432

/-! Full numbered actual physical based bank simultaneous external/inner
locality. The union retains every pair and FrameOrder path in the
original table; only actual stored links read by these paths matter. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n
local notation "Y"=>X×X

theorem rawTopNativeTwoStageBasedBankLocal432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(p q:Y)
    (h:∀i j:I,∀o:FrameOrder,∀d∈rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) i j o,
      ∀c:Fin 3,p.1 (d.1,c)=q.1 (d.1,c)∧p.2 (d.1,c)=q.2 (d.1,c)):
    rawTopNativeTwoStageActualBasedBank432 U r lift σ p=rawTopNativeTwoStageActualBasedBank432 U r lift σ q:=by
  funext i j o a b
  unfold rawTopNativeTwoStageActualBasedBank432
  rw [rawTopNativeTwoStageBasedPairRead432,rawTopNativeTwoStageBasedPairRead432,
    rawTopNativeTwoStageWordLocal432 U _ p q (h i j o)]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageBasedBankLocal432
