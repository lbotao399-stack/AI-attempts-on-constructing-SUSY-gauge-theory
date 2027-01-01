import Step05ActualNativeTwoStageInsertedWord432
import Step05ActualNativeInsertedBasedPairRead432

/-! Exact true original based matrix bank on two independent
physical left insertions. Every pair member is the same actual
ordered preliminary/pair/reverse descriptor word, now retaining
both original exp factors per stored read. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix.Norms.L2Operator BigOperators ContDiff Topology
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n
local notation "Y"=>X×X

theorem rawTopNativeTwoStageBasedPairRead432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(i j:I)(o:FrameOrder)(a:Y):
    actualFramePairMatrix (actualOldPhysicalInsertedField432 U a.1) (actualOrderedFrameTable r lift σ) a.2 i j o=
      rawTopNativeTwoStageWordMatrix432 U (rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) i j o) a:=by
  rw [rawTopNativeInsertedBasedPairRead432,rawTopNativeInsertedWordMatrixGroup432,rawTopNativeTwoStageWordMatrixGroup432]

def rawTopNativeTwoStageActualBasedBank432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(a:Y):ActualOldBasedMatrixBank432 I:=
  fun i j o x y=>actualFramePairMatrix (actualOldPhysicalInsertedField432 U a.1) (actualOrderedFrameTable r lift σ) a.2 i j o x y

theorem rawTopNativeTwoStageActualBasedBankSmooth432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    ContDiff ℝ ⊤ (rawTopNativeTwoStageActualBasedBank432 U r lift σ):=by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro o
  apply contDiff_pi.mpr
  intro x
  apply contDiff_pi.mpr
  intro y
  have h:ContDiff ℝ ⊤ (fun a:Y=>actualFramePairMatrix (actualOldPhysicalInsertedField432 U a.1) (actualOrderedFrameTable r lift σ) a.2 i j o):=by
    simp_rw [rawTopNativeTwoStageBasedPairRead432 U r lift σ i j o]
    exact rawTopNativeTwoStageWordSmooth432 U _
  exact (rawTopNativeMat2EntryCLM432 x y).contDiff.comp h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageBasedPairRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageActualBasedBankSmooth432
