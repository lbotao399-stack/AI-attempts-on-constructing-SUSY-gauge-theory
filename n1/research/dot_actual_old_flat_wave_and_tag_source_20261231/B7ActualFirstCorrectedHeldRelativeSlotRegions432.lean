import B7ActualFirstVariableCorrectedHeldCompletePrimitives432
import B7ActualFirstVariableCorrectedHeldGraphLog432
/-! Real corrected comparison list fed to the literal chronological
three-list CAR consumer. Preserve original order and slot signs. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedVariableAssembly
open Step17Source.Occupied.Marked
open Step17Source.Occupied.Marked.CorrectedPair Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualCommonTreeGauge851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851
open Paper.ActualAuthorGeneratedExteriorRead432
open Matrix
open scoped BigOperators Matrix

variable {N M : ℕ+} {Read FineCell CoarseCell I R : Type}
  [Fintype I] [DecidableEq I] [Fintype R]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩

variable (A : ActualFirstHeldPhysicalCoordinates N I R)

def actualRelativePhysicalSlotTerm (n:ℕ+)
    (t:PhysicalComparisonTerm (Paper.Component n)) : PhysicalComparisonTerm (Slot n) :=
  (t.1, t.2.map (Sum.map (slotEquiv n) (slotEquiv n)))

theorem actualRelativePhysicalSlot_halfCAR (n:ℕ+)
    (x y:SignedSlot (Paper.Component n)) :
    actualComparisonHalfCAR (Sum.map (slotEquiv n) (slotEquiv n) x)
      (Sum.map (slotEquiv n) (slotEquiv n) y) =
      actualComparisonHalfCAR x y := by
  cases x <;> cases y <;> simp [actualComparisonHalfCAR]

def firstRelativeSlotRegions
    (L:ℕ)(cutF:Paper.Lattice N)(U:Config M.val)
    (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (S:Finset (Link N.val))
    (prior:List (List (PhysicalComparisonTerm (Slot N))))
    (z:A.used→ℝ) :
    List (List (PhysicalComparisonTerm (Slot N))) :=
  let pair := actualFirstCorrectedPair A L cutF U gf gc CF CC fitF fitC
    aF aC d0 χ forest z
  prior ++ (actualRelativeSelectedSites forest S).toList.map
    (fun x => (actualRelativeBankFromHeldForest cutF (A.rawMID cutF z)
      pair.original.Vstar forest x).map (actualRelativePhysicalSlotTerm N))


end Step17Source.Occupied.Marked.CorrectedVariableAssembly
