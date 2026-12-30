import OriginalActualWickOrderedRecords851

/-! Relabelling the ordered Wick recursion preserves both signs and list multiplicities. The map need not be injective. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851
variable {S T V : Type} [AddCommGroup V] [Module ℂ V] (f : S → T)

def renameRecord (t : WickRecord S) : WickRecord T :=
  ⟨t.opens.map f,t.pairs.map (Prod.map f f),t.sign⟩

theorem reindex_first (i : S) (w : List S) :
    firstContractRecords (f i) (w.map f) = (firstContractRecords i w).map (renameRecord f) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [List.map_cons,firstContractRecords,ih,List.map_map]
    rfl

theorem reindex_extend (i : S) (t : WickRecord S) :
    extendFirstRecord (f i) (renameRecord f t) =
      (extendFirstRecord i t).map (renameRecord f) := by
  simp only [extendFirstRecord,renameRecord,List.map_cons,reindex_first,List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  simp [renameRecord]

theorem reindex_records (w : List S) :
    actualWickRecords (w.map f) = (actualWickRecords w).map (renameRecord f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons,actualWickRecords,ih,List.flatMap_map,List.map_flatMap,
      reindex_extend]

theorem reindex_open (o : T → V) (w : List S) :
    openProduct o (w.map f) = openProduct (o ∘ f) w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons,openProduct,ih,Function.comp_apply]

theorem reindex_state (o : T → V) (c : T → T → ℂ) (w : List S) :
    recordsValue o c (actualWickRecords (w.map f)) =
      recordsValue (o ∘ f) (fun i j => c (f i) (f j)) (actualWickRecords w) := by
  rw [reindex_records,recordsValue,recordsValue,List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro t _
  simp only [Function.comp_apply,evaluateRecord,renameRecord,pairProduct,List.map_map,reindex_open]
  rfl

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.renameRecord
#print axioms XuGap.PhysicalKeys.reindex_first
#print axioms XuGap.PhysicalKeys.reindex_extend
#print axioms XuGap.PhysicalKeys.reindex_records
#print axioms XuGap.PhysicalKeys.reindex_open
#print axioms XuGap.PhysicalKeys.reindex_state
