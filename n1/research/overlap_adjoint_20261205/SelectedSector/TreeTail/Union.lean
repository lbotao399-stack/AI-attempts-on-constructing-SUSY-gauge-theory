import TreeTail.Residue

/-! One cost on the union of stored keys, even with intersecting regions. The resulting statistic dominates both separate tests. -/
namespace XuGap.TreeTail
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PhysicalComparison (mask perimeter bonds)
open PatchGap (Plaquette)
open FrameComparison (boundary)
open scoped Classical
variable {m : ℕ} [NeZero m] (S : Finset (Plaquette m)) (B : Finset (Link m))
    (w v : Link m → ℝ) (f : Plaquette m → ℝ)

def charge :=
  (∑ b ∈ B ∪ bonds S, w b) + (∑ q ∈ S, max 0 (f q - 4 * perimeter w q)) / 24

theorem all (h : ∀ b, w b ≤ v b)
    (k : ∀ q ∈ S, f q ≤ 4 * perimeter v q) :
    charge S B w f ≤ ∑ b ∈ B ∪ bonds S, v b := by
  have e := (residual S w v f h k).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right (s₁:=B))
      (fun i _ _ => sub_nonneg.mpr (h i))) (by norm_num : (0:ℝ) ≤ 24))
  rw [Finset.sum_sub_distrib] at e
  unfold charge
  linarith only [e]

theorem covers (h : ∀ b, 0 ≤ w b) :
    max (∑ b ∈ B ∪ bonds S, w b) ((∑ q ∈ S, f q)/24) ≤ charge S B w f := by
  have e := (pay S w h).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right (s₁:=B))
      (fun i _ _ => h i)) (by norm_num : (0:ℝ) ≤ 6))
  have d := Finset.sum_le_sum (s:=S) fun q _ => le_max_right 0 (f q - 4 * perimeter w q)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at d
  unfold charge
  refine max_le (le_add_of_nonneg_right (div_nonneg
    (Finset.sum_nonneg fun _ _ => le_max_left _ _) (by norm_num))) ?_
  linarith only [d,e]

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.charge
#print axioms XuGap.TreeTail.all
#print axioms XuGap.TreeTail.covers
