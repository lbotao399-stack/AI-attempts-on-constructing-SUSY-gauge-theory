import Step05ActualNativeInsertedPathUniformOrder432
import Step05ActualNativeBasedBankUniformJet432

/-! Exact actual original complete based-pair matrix read at any
background U and any physical inserted input a, using all original
ordered preliminary/pair/reverse occurrences. No fitted bank. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix.Norms.L2Operator BigOperators ContDiff Topology
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n

theorem rawTopNativeInsertedBasedPairRead432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(i j:I)(o:FrameOrder)(a:X):
    actualFramePairMatrix U (actualOrderedFrameTable r lift σ) a i j o=
      rawTopNativeInsertedWordMatrix432 U (rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) i j o) a:=by
  rw [←actualOldPhysicalPairMatrixInsertion432,←actualOldBasedPhysicalPairEntry432]
  unfold actualOldOrderedCompactBasedPair432 rawTopNativeBasedPairDescriptors432
  simp_rw [rawTopNativeInsertedWordMatrixAppend432,rawTopNativeInsertedWordMatrixGroup432,
    rawTopNativeInsertedPathGroupRead432,actualOldRawFramePathGroupAtZero432,fund_mul]

def rawTopNativeInsertedActualBasedBank432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(a:X):ActualOldBasedMatrixBank432 I:=
  fun i j o x y=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) a i j o x y

theorem rawTopNativeInsertedActualBasedBankSmooth432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    ContDiff ℝ ⊤ (rawTopNativeInsertedActualBasedBank432 U r lift σ):=by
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
  have h:ContDiff ℝ ⊤ (fun a:X=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) a i j o):=by
    simp_rw [rawTopNativeInsertedBasedPairRead432 U r lift σ i j o]
    exact rawTopNativeInsertedWordSmooth432 U _
  exact (rawTopNativeMat2EntryCLM432 x y).contDiff.comp h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeInsertedBasedPairRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeInsertedActualBasedBankSmooth432
