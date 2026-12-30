import GroupedPaths.PartialRows

/-! Inside one fixed list the continuation is a half-sum of two separately budgeted orientations. Hence there is no additional factor for antisymmetrizing that block. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω f c : Type} {α : ℝ} [Fintype f]

variable {n t : Type} [Fintype t]
    (Y : Paths Ω α n f) (M Mc : Paths Ω α f f) (X : Paths Ω α f n)
    (e : t → n) {b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : M.both b) (hc : Mc.both b)
    (hX : ∀ k, ∑ j, X.price k (e j) ≤ u) (hY : ∀ k, ∑ j, Y.price (e j) k ≤ v)

include hu hv hm hc hX hY in
theorem ordered_block (i : n) :
    (∑ j, (ordered Y M Mc X).price i (e j)) ≤
      X.transpose.row i * b * v + Y.row i * b * u ∧
    (∑ j, (ordered Y M Mc X).price (e j) i) ≤
      X.transpose.row i * b * v + Y.row i * b * u := by
  simp only [ordered, Paths.add_price, Paths.transpose_price, Matrix.add_apply,
    Matrix.transpose_apply, Finset.sum_add_distrib]
  constructor
  · exact add_le_add (Y.triple_reverse M X e hv hm.2 hY i) (Y.triple_over Mc X e hu hc.1 hX i)
  · rw [add_comm _ (Y.row i * b * u)]
    exact add_le_add (Y.triple_over M X e hu hm.1 hX i) (Y.triple_reverse Mc X e hv hc.2 hY i)

include hu hv hm hc hX hY in
theorem continued_block (side : n → ActualList) (d : ActualList)
    (hd : ∀ j, side (e j) = d) (i : n) :
    (∑ j, (continuation side (ordered Y M Mc X)).price i (e j)) ≤
      X.transpose.row i * b * v + Y.row i * b * u ∧
    (∑ j, (continuation side (ordered Y M Mc X)).price (e j) i) ≤
      X.transpose.row i * b * v + Y.row i * b * u := by
  obtain ⟨p,q⟩ := ordered_block Y M Mc X e hu hv hm hc hX hY i
  simp only [continuation_price, hd]
  by_cases h : side i = d
  · simp only [if_pos h, if_pos h.symm]
    exact ⟨reflected_block p q, reflected_block q p⟩
  · simp only [if_neg h, if_neg (Ne.symm h)]
    exact ⟨p,q⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.ordered_block
#print axioms XuGap.GroupedPaths.continued_block
