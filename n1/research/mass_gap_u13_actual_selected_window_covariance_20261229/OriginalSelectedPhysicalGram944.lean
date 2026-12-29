import XuGap.OriginalSelectedWindowDefect944

/-! November Lemma 10.5: the physical precision is an identity-completed
Gram of the selected active slice. A row is removed only when every
active entry vanishes. This retains all rows crossing a window,
and is the same original row map used by a physical flag assignment. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def selectedPhysicalGram944 (L:Matrix J I ℝ) (P:Finset I) (W:Finset J) :
    Matrix I I ℝ :=
  fun i k=> if i∈P ∧ k∈P then ∑ j∈W,L j i*L j k else (1:Matrix I I ℝ) i k

omit [Fintype I] [DecidableEq J] in
theorem selectedPhysicalGramRetain944 (L:Matrix J I ℝ) (P:Finset I) (W:Finset J)
    (hW:∀ j∉W,∀ i∈P,L j i=0)
    (i k:I) (hi:i∈P) (hk:k∈P) :
    selectedPhysicalGram944 L P W i k = (Lᴴ*L) i k := by
  rw [selectedPhysicalGram944,if_pos ⟨hi,hk⟩,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj=>by rw [hW j hj i hi,zero_mul])

omit [Fintype I] [DecidableEq J] in
theorem selectedPhysicalWindowGram944 (L:Matrix J I ℝ) (P O:Finset I) (W:Finset J)
    (hW:∀ j∉W,∀ i∈P,L j i=0) (hO:O⊆P) :
    (selectedPhysicalGram944 L P W).submatrix (fun i:O=>i.val) (fun i:O=>i.val) =
      (L.submatrix id (fun i:O=>i.val))ᴴ*(L.submatrix id (fun i:O=>i.val)) := by
  ext i k
  rw [Matrix.submatrix_apply,selectedPhysicalGramRetain944 L P W hW i.val k.val
    (hO i.property) (hO k.property)]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem selectedPhysicalInactive944 (L:Matrix J I ℝ) (P:Finset I) (W:Finset J)
    (i k:I) (hi:i∉P) :
    selectedPhysicalGram944 L P W i k=(1:Matrix I I ℝ) i k := by
  simp [selectedPhysicalGram944,hi]

#print axioms selectedPhysicalGramRetain944
#print axioms selectedPhysicalWindowGram944
#print axioms selectedPhysicalInactive944
end XuGap
