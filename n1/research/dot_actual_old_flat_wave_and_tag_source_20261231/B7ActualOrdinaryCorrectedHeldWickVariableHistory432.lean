import B7ActualVariableOrdinaryHistoryPhysicalWickGraphLog432
/-! Actual ordinary selected physical raw reconstruction with full
literal variable-history numerical primitive source. The actual
selected field source is the same true Windows/Rows and used draw,
not a second law. GinW remains the genuine incoming stationary
coefficient on W, not supplied by this file. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedOrdinaryVariable
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.CorrectedPair
open Step17Source.Occupied.Marked.CorrectedOrdinary Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
open Paper.ActualAuthorGeneratedExteriorRead432 Matrix
open Step17Source.Occupied.Marked.CorrectedVariableAssembly
open XuGap.ActualWickOrderedRecords851 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix

variable {N M : ℕ+} {Read FineCell CoarseCell I R : Type}
  [Fintype I] [DecidableEq I] [Fintype R]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

variable (A : ActualOrdinaryHeldPhysicalCoordinates N I R)

def wickCorrectedVariableHistory
    (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readW readX readVs:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (GinW:Config N.val→ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (wave:ℂ)(z:A.used→ℝ):ActualPhysicalWickPrimitiveBank N M Read :=
  let p := A.correctedPair step.L U gf gc CF CC fitF fitC aF aC d0 χ forest z
  let fm := fun V => actualCenteredFineField N step.L A.cut (actualNativeFieldToPaper N A.cut V)
  let fc := actualCenteredFineCut N step.L A.cut
  let cm := actualCenteredCoarseField M cutC
    (actualNativeFieldToPaper M cutC p.original.Ustar)
  let fr := fun r => r ∘ actualCenteredFineRead N step.L A.cut
  actualHistoryOrdinaryWickSharpDistinctP1 step tail
    (fm p.W) (fm p.original.Vcolumn) cm fc (actualCenteredCoarseCut M step.L cutC)
    η K a (fr readW) (fr readX)
    (readC ∘ actualCenteredCoarseRead M step.L cutC) (GinW p.W)
    (fm p.original.Vstar) (fr readVs) wave

end Step17Source.Occupied.Marked.CorrectedOrdinaryVariable
