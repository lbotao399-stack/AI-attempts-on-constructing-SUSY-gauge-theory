import CanonicalBlocks.ThreeLists
import CanonicalBlocks.Zero

/-! Justify the original zero test on the concatenation of the centered and inherited lists. A raw comparison repetition is deliberately outside this test. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948 GroupedPaths
open scoped Matrix
variable {F : Type} [Fintype F] [DecidableEq F]
    (Pplus J Pminus P M : Matrix F F ℂ)
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
open ActualExteriorCoefficientRead851 ActualWickLetterWeight851

theorem internal_alternation (i k : ActualSlots F) (same : actualSide i = actualSide k)
    (earlier : actualSide i ≠ .comparison) :
    original Pplus J Pminus P M i k + original Pplus J Pminus P M k i = 0 := by
  simp only [original,earlier,false_and,and_false,if_false,physicalPair,
    continuedPair_same _ _ _ _ same,continuedPair_same _ _ _ _ same.symm]
  ring

variable (u v : List (ActualSlots F)) (left : ∀ i ∈ u, actualSide i = .raw)
    (right : ∀ i ∈ v, actualSide i = .inherited)

omit [Fintype F] [DecidableEq F] in
include left right in
theorem earlier_lists (i : ActualSlots F) (hi : i ∈ u++v) : actualSide i ≠ .comparison := by
  rcases List.mem_append.mp hi with hu | hv
  · simp [left i hu]
  · simp [right i hv]

include left right in
theorem repeated_prefix (dupe : ¬(u++v).Nodup) :
    ops (original Pplus J Pminus P M) (u++v) = 0 := by
  rw [ops_append]
  by_cases hu : u.Nodup
  · have hv : ¬v.Nodup := by
      refine fun h => dupe (List.nodup_append.mpr ⟨hu,h,?_⟩)
      intro i hi k hk e
      subst k
      exact (show ActualList.raw ≠ .inherited by decide) ((left i hi).symm.trans (right i hk))
    rw [repeated _ v hv (fun i hi k hk => internal_alternation Pplus J Pminus P M i k
      ((right i hi).trans (right k hk).symm) (by simp [right i hi])),mul_zero]
  · rw [repeated _ u hu (fun i hi k hk => internal_alternation Pplus J Pminus P M i k
      ((left i hi).trans (left k hk).symm) (by simp [left i hi])),zero_mul]

include left right in
theorem discard {Y : Type} [LinearOrder Y] (O : ActualSlots F → List Y)
    (a : ActualSlots F → Y → ℂ) (y : Finset Y) (w : List (F × Bool)) (dupe : ¬(u++v).Nodup) :
    actualTableRead O a (original Pplus J Pminus P M) (u++v++w.map (inject F)) y = 0 :=
  zero_block _ O a [] (u++v) _ (repeated_prefix Pplus J Pminus P M u v left right dupe) y

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.internal_alternation
#print axioms XuGap.CanonicalBlocks.earlier_lists
#print axioms XuGap.CanonicalBlocks.repeated_prefix
#print axioms XuGap.CanonicalBlocks.discard
