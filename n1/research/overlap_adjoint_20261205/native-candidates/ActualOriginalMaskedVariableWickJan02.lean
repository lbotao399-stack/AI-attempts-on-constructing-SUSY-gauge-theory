import ActualOriginalMaskedOneSiteBanksJan02
import B7ActualFirstVariableCorrectedHeldWick432
import B7ActualVariableOrdinaryHistoryPhysicalWickGraphLog432
import ActualOldCenteredSlotFiniteWick432
import ActualOldResolvedWickCommonChart432

/-!
Actual original variable-index masked source. The same corrected
compatible P0 field, separate raw column X, independent incoming
P1 field and repaired coarse W enter the EXISTING native variable
sharp three-list constructors. The latter use free end banks plus
paired raw-minus-flat grouped corrections, not a coarse finite norm
substitute. Source candidate, pending strict replay/actual keep and
source receipts. Off-cap P1 is a bounded numerical extension, not
an assertion of a physical occupying projection there.
-/
noncomputable section
namespace Step17Source.Occupied.OriginalMaskedVariableWickJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualCommonTreeGauge851 XuGap.ActualOriginalMaskFrozenCommonFineJan02
open XuGap.ActualNativeCanonicalLiftPath851

variable {Read:Type}(N M:ℕ+)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

/-- The actual first step variable box order is step.J-1. The original
first stationary Gin is zero; Gout is its actual generated row. -/
def firstMaskedVariableBank (step:ActualOrdinaryHistoryStep)
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead incomingRead:Link N.val→List Read)
    (coarse:Link M.val→List Read)
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    OneSiteStepBank N M Read :=
  let F0 := centeredFineOfOriginal N step.L cutF (maskFrozenFine step.L W U V assigned F d0 χ)
  let X := centeredFineOfOriginal N step.L cutF (rawColumn step.L W U F d0 χ)
  let V1 := centeredFineOfOriginal N step.L cutF V
  let U0 := centeredCoarseOfOriginal M cutC W
  let f := actualCenteredFineCut N step.L cutF
  let c := actualCenteredCoarseCut M cutC
  let rF := fineReadOfOriginal N step.L cutF
    (correctedFineRead N M step.L assigned F raw repaired assignment coarse)
  let rX := fineReadOfOriginal N step.L cutF colRead
  let rV := fineReadOfOriginal N step.L cutF incomingRead
  let rC := coarseReadOfOriginal M cutC coarse
  ⟨actualFirstVariableCorrectedSharpWickDistinctP1 step.L (step.J-1) step.hL
      F0 X V1 U0 f c η K a rF rX rV rC z,
   actualFirstVariableCorrectedGraph step.L (step.J-1) step.hL
      F0 X U0 f c η K a rF rX rC Gout z,
   actualFirstVariableCorrectedContour step.L (step.J-1) step.hL
      F0 X U0 f c η K a rF rX rC z⟩

/-- The genuine finer spin-width/order history is tail, supplied from
the actual preceding accepted chronology. At the next output width
the exact native smoothing bank uses step::tail, not a new fixed-W
box or an independently chosen alias average. -/
def ordinaryMaskedVariableBank (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead incomingRead:Link N.val→List Read)
    (coarse:Link M.val→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    OneSiteStepBank N M Read :=
  let F0 := centeredFineOfOriginal N step.L cutF (maskFrozenFine step.L W U V assigned F d0 χ)
  let X := centeredFineOfOriginal N step.L cutF (rawColumn step.L W U F d0 χ)
  let V1 := centeredFineOfOriginal N step.L cutF V
  let U0 := centeredCoarseOfOriginal M cutC W
  let f := actualCenteredFineCut N step.L cutF
  let c := actualCenteredCoarseCut M cutC
  let rF := fineReadOfOriginal N step.L cutF
    (correctedFineRead N M step.L assigned F raw repaired assignment coarse)
  let rX := fineReadOfOriginal N step.L cutF colRead
  let rV := fineReadOfOriginal N step.L cutF incomingRead
  let rC := coarseReadOfOriginal M cutC coarse
  ⟨actualHistoryOrdinaryWickSharpDistinctP1 step tail
      F0 X U0 f c η K a rF rX rC Gin V1 rV z,
   actualHistoryOrdinaryGraph step tail
      F0 X U0 f c η K a rF rX rC Gin Gout z,
   actualHistoryOrdinaryContour step tail
      F0 X U0 f c η K a rF rX rC Gin z⟩

/-- Direct corresponding actual contour shape at zero fields and
zero wave with precisely the prior Gin labels retained at zero value,
same original variable history and same current path reads. -/
def ordinaryMaskedVariableFlatContour (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead:Link N.val→List Read)(coarse:Link M.val→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read):
    ActualRootContourPathFamily (SpinCompression N M) Read :=
  actualHistoryOrdinaryContour step tail (fun _=>1) (fun _=>1) (fun _=>1)
    (actualCenteredFineCut N step.L cutF) (actualCenteredCoarseCut M cutC) η K a
    (fineReadOfOriginal N step.L cutF
      (correctedFineRead N M step.L assigned F raw repaired assignment coarse))
    (fineReadOfOriginal N step.L cutF colRead) (coarseReadOfOriginal M cutC coarse)
    (Gin.scale 0) 0

/-- Direct corresponding extracted scalar contour at zero fields and
SAME trial wave with precisely the prior Gin labels retained at zero value,
same original variable history and same current path reads. -/
def ordinaryMaskedVariableTrialFlatContour (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead:Link N.val→List Read)(coarse:Link M.val→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)(z:ℂ):
    ActualRootContourPathFamily (SpinCompression N M) Read :=
  actualHistoryOrdinaryContour step tail (fun _=>1) (fun _=>1) (fun _=>1)
    (actualCenteredFineCut N step.L cutF) (actualCenteredCoarseCut M cutC) η K a
    (fineReadOfOriginal N step.L cutF
      (correctedFineRead N M step.L assigned F raw repaired assignment coarse))
    (fineReadOfOriginal N step.L cutF colRead) (coarseReadOfOriginal M cutC coarse)
    (Gin.scale 0) z

/-- The actual finite O,C numerical values/read maps come from the
complete resolved bank itself by the existing exact centered slot
reindex. Its keep must be the actual retained countable path labels. -/
def resolveActualVariableBank (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (B:OneSiteStepBank N M Read)(keep:ActualOldPrimitiveFiniteSelection432 N M B.wick):
    ActualOldResolvedWick432 N M Read :=
  actualOldResolveWick432 N M L cutF cutC B.wick keep

/-- Actual same-label finite keep under chart variation. The native
agreement carries the actual complete path-label shape and read
equalities; no requirement that unrelated chart values coincide. -/
def resolveActualVariableBankOnChart (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    {B B':OneSiteStepBank N M Read}{agree:Read→Prop}
    (h:ActualPhysicalWickReadAgreement432 B.wick B'.wick agree)
    (keep:ActualOldPrimitiveFiniteSelection432 N M B.wick):
    ActualOldResolvedWick432 N M Read :=
  actualOldResolveWickOnChart432 L cutF cutC h keep

/-- The direct physical O,C matrices and read decoders are the
original actual three-list values of these very same resolved nine
primitive banks. The finite keep is fixed by the actual path labels. -/
def resolvedActualOpen (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (B:OneSiteStepBank N M Read)(keep:ActualOldPrimitiveFiniteSelection432 N M B.wick) :=
  actualOldResolvedOpen432 N M (resolveActualVariableBank N M L cutF cutC B keep)
def resolvedActualPair (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (B:OneSiteStepBank N M Read)(keep:ActualOldPrimitiveFiniteSelection432 N M B.wick) :=
  actualOldResolvedPair432 N M (resolveActualVariableBank N M L cutF cutC B keep)

end Step17Source.Occupied.OriginalMaskedVariableWickJan02
end
#print axioms Step17Source.Occupied.OriginalMaskedVariableWickJan02.firstMaskedVariableBank
#print axioms Step17Source.Occupied.OriginalMaskedVariableWickJan02.ordinaryMaskedVariableBank
#print axioms Step17Source.Occupied.OriginalMaskedVariableWickJan02.ordinaryMaskedVariableFlatContour
#print axioms Step17Source.Occupied.OriginalMaskedVariableWickJan02.resolveActualVariableBank

#print axioms Step17Source.Occupied.OriginalMaskedVariableWickJan02.resolveActualVariableBankOnChart
#print axioms Step17Source.Occupied.OriginalMaskedVariableWickJan02.resolvedActualOpen
#print axioms Step17Source.Occupied.OriginalMaskedVariableWickJan02.resolvedActualPair

#print axioms Step17Source.Occupied.OriginalMaskedVariableWickJan02.ordinaryMaskedVariableTrialFlatContour
