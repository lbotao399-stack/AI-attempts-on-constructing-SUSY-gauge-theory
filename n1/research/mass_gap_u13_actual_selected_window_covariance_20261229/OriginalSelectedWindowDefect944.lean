import XuGap.ActualStationaryHessianRows948

/-! Original Lemma 10.6: one actual selected column window per root.
Each column uses the compression of the very same precision matrix,
including its crossing-row contributions. The off-window defect is
exactly the masked product, not an assumed independent error. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
open ActualStationaryHessianRows948
variable {I:Type*} [Fintype I] [DecidableEq I]

def selectedWindowColumn944 (O:I→Finset I) (r:∀ j:I, O j→ℂ) : Matrix I I ℂ :=
  fun i j=> if hi:i∈O j then r j ⟨i,hi⟩ else 0

theorem selectedWindowProductInside944 (O:I→Finset I) (A:Matrix I I ℂ)
    (r:∀ j:I,O j→ℂ) (i j:I) (hi:i∈O j) :
    (A*selectedWindowColumn944 O r) i j=
    ((A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val))*ᵥ r j) ⟨i,hi⟩ := by
  classical
  unfold selectedWindowColumn944
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  change (∑ k:I,A i k*(if hk:k∈O j then r j ⟨k,hk⟩ else 0))=
    ∑ k:O j,A i k.val * r j k
  let f:I→ℂ := fun k=>A i k*(if hk:k∈O j then r j ⟨k,hk⟩ else 0)
  change ∑ k:I,f k = _
  rw [←Finset.sum_subset (show O j⊆Finset.univ from Finset.subset_univ _) (f:=f) (fun k _ hk=>by simp [f,hk])]
  rw [Finset.sum_subtype (O j) (fun _=>Iff.rfl) f]
  apply Finset.sum_congr rfl
  intro k _
  simp [f,k.property]


theorem selectedWindowDefectExact944 (O:I→Finset I) (A:Matrix I I ℂ)
    (r:∀ j:I,O j→ℂ) (hj:∀ j,j∈O j)
    (hSolve:∀ j,(A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val))*ᵥ r j=
      Pi.single ⟨j,hj j⟩ 1) :
    A*selectedWindowColumn944 O r-1 =
      fun i j=>if i∈O j then 0 else (A*selectedWindowColumn944 O r) i j := by
  ext i j
  by_cases hi:i∈O j
  · rw [if_pos hi]
    simp only [Matrix.sub_apply,selectedWindowProductInside944 O A r i j hi,hSolve]
    by_cases h:i=j
    · subst i; simp
    · have hh : (⟨i,hi⟩:O j)≠⟨j,hj j⟩ := fun e=>h (congrArg Subtype.val e)
      rw [Pi.single_eq_of_ne hh]
      simp [Matrix.one_apply, h]
  · rw [if_neg hi]
    have ne:i≠j:=fun h=>hi (h ▸ hj j)
    simp [Matrix.sub_apply,Matrix.one_apply,ne]

#print axioms selectedWindowProductInside944
#print axioms selectedWindowDefectExact944
end XuGap
