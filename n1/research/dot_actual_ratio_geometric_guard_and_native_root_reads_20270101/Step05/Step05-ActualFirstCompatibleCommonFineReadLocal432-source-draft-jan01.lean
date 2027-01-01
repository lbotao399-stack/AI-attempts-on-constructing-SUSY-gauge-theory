import Step05ActualFirstCompatibleCommonFineReadExpansion432
import Step05ActualCommonFineNativeReadLocal432

/-! Original first compatible W parser re-entry to the native checked
commonFineReadLocal432, using the actual unchanged auxiliary tree
record. All actual repair/relative selection guard metadata stay
in the complete projected support. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Marked.CorrectedPair
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairClippedField851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (F:ActualAuxiliaryForestPaths N.val)(L:ℕ)

theorem actualFirstCompatibleCommonFineReadLocal432
    (V V' Vs Vs':Config N.val)(Us Us':Config M.val)
    (d0:ℝ)(χ:ℝ→ℝ)(e:Link N.val)
    (hV:∀l∈(actualFirstCompatibleCommonFineExpansion432 N M F L).midRaw e,V l=V' l)
    (hVs:∀l∈(actualFirstCompatibleCommonFineExpansion432 N M F L).incoming e,Vs l=Vs' l)
    (hUs:∀l∈(actualFirstCompatibleCommonFineExpansion432 N M F L).coarse e,Us l=Us' l):
    commonFine L Us V Vs (actualAuxiliaryCommonForest F) d0 χ e=
      commonFine L Us' V' Vs' (actualAuxiliaryCommonForest F) d0 χ e:=by
  apply commonFineReadLocal432
  · intro l hl
    apply hV
    simpa [actualFirstCompatibleCommonFineExpansion432,actualFirstCommonFineTreeReads432,
      commonFineUndoReads432,actualAuxiliaryCommonForest] using hl
  · intro l hl
    apply hVs
    simpa [actualFirstCompatibleCommonFineExpansion432,actualFirstCommonFineTreeReads432,
      commonFineClippedReads432,commonFineUndoReads432,actualAuxiliaryCommonForest] using hl
  · intro l hl
    apply hUs
    simp [actualFirstCompatibleCommonFineExpansion432,actualFirstXCoarseRead432,
      ←show commonFineCoarseRead432 (m:=M.val) L e=actualFirstXCoarseRead432 L e from rfl,hl]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCompatibleCommonFineReadLocal432
