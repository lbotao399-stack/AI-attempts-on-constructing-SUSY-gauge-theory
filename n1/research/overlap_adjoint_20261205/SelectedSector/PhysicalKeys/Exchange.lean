import OriginalActualWickCrossComponentSwap851

/-! Swap two signed blocks inside the original word, allowing any prefix and suffix. The forward and reverse zero conditions are distinct. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators

open ActualWickOrderedRecords851 ActualWickCrossComponentSwap851
variable {S V : Type} [AddCommGroup V] [Module ℂ V]

theorem append_apply (u : S → V) (d : S → Module.Dual ℂ V) (a b : List S) :
    actualWickState u d (a ++ b) = actualApplyWord u d a (actualWickState u d b) := by
  induction a with
  | nil => rfl
  | cons i t ih => rw [List.cons_append,actualWickState,ih]; rfl

variable [DecidableEq S] (o : S → V) (c : S → S → ℂ)
    (pre a b post : List S) (zero : ∀ i ∈ a, ∀ j ∈ b, c i j = 0 ∧ c j i = 0)

include zero in
theorem swap_records :
    recordsValue o c (actualWickRecords (pre ++ (a ++ (b ++ post)))) =
      ((-1:ℂ)^(a.length*b.length)) •
        recordsValue o c (actualWickRecords (pre ++ (b ++ (a ++ post)))) := by
  have cr : ∀ i ∈ a, ∀ j ∈ b,
      signedContraction S c i (signedBasis S j) = 0 ∧
      signedContraction S c j (signedBasis S i) = 0 := by
    intro i hi j hj
    rw [actualSignedContractionRead,actualSignedContractionRead]
    exact zero i hi j hj
  rw [← actualOccupiedOrderedWickOpen,← actualOccupiedOrderedWickOpen]
  simp only [append_apply]
  rw [actualCrossWordSwap _ _ a b _ cr,actualApplyWordSMul,map_smul]

include zero in
theorem swap_even (ev : Even a.length) :
    recordsValue o c (actualWickRecords (pre ++ (a ++ (b ++ post)))) =
      recordsValue o c (actualWickRecords (pre ++ (b ++ (a ++ post)))) := by
  have cr : ∀ i ∈ a, ∀ j ∈ b,
      signedContraction S c i (signedBasis S j) = 0 ∧
      signedContraction S c j (signedBasis S i) = 0 := by
    intro i hi j hj
    rw [actualSignedContractionRead,actualSignedContractionRead]
    exact zero i hi j hj
  rw [← actualOccupiedOrderedWickOpen,← actualOccupiedOrderedWickOpen]
  simp only [append_apply]
  rw [actualEvenComponentSwap _ _ a b _ ev cr]

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.append_apply
#print axioms XuGap.PhysicalKeys.swap_records
#print axioms XuGap.PhysicalKeys.swap_even
