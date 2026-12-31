import OriginalActualCompleteThreeListPrice948

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix
namespace OriginalActualCompletePathMatrix948
open OriginalOffcapInheritedThreeListPair948
variable {n : Type}

/-- The full actual three-list continuation keeps both orientation labels
only on a same-list entry. Mixed physical pairs retain their own order. -/
noncomputable def chooseSource (side : n → ActualList) (A : PathMatrix n n) (i j : n) :
    PathMatrix n n := if side i = side j then antiPath A else A

noncomputable def continuedPath (side : n → ActualList) (A : PathMatrix n n) :
    PathMatrix n n where
  Path i j := (chooseSource side A i j).Path i j
  finite i j := (chooseSource side A i j).finite i j
  coef i j := (chooseSource side A i j).coef i j
  weight i j := (chooseSource side A i j).weight i j
  weight_nonneg i j := (chooseSource side A i j).weight_nonneg i j

theorem continuedPath_signed (side : n → ActualList) (A : PathMatrix n n) (i j : n) :
    signed (continuedPath side A) i j = continuedPair side (signed A) i j := by
  change signed (chooseSource side A i j) i j = _
  by_cases h : side i = side j
  · rw [continuedPair_same side _ _ _ h]
    simp only [chooseSource, if_pos h, antiPath, signed_addPath, signed_scalePath,
      signed_transposePath, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply]
    ring
  · rw [continuedPair_mixed side _ _ _ h]
    simp [chooseSource, h]

theorem continuedPath_price_le (side : n → ActualList) (A : PathMatrix n n) (i j : n) :
    absPrice (continuedPath side A) i j ≤ absPrice A i j + absPrice A j i := by
  change absPrice (chooseSource side A i j) i j ≤ _
  by_cases h : side i = side j
  · simp only [chooseSource, if_pos h, antiPath_absPrice, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    linarith [absPrice_nonneg A i j, absPrice_nonneg A j i]
  · simp only [chooseSource, if_neg h]
    exact le_add_of_nonneg_right (absPrice_nonneg A j i)

theorem continuedPathBoth [Fintype n] (side : n → ActualList) (A : PathMatrix n n)
    (b : ℝ) (hA : PathBoth A b) : PathBoth (continuedPath side A) (2*b) := by
  constructor
  · intro i
    calc
      (∑ j, absPrice (continuedPath side A) i j) ≤ ∑ j, (absPrice A i j+absPrice A j i) :=
        Finset.sum_le_sum (fun j _ => continuedPath_price_le side A i j)
      _ = (∑ j, absPrice A i j)+(∑ j, absPrice A j i) := Finset.sum_add_distrib
      _ ≤ 2*b := by
        have h := hA.2 i
        rw [absPrice_transposePath] at h
        simp only [Matrix.transpose_apply] at h
        linarith [hA.1 i]
  · intro j
    rw [absPrice_transposePath]
    calc
      (∑ i, (absPrice (continuedPath side A))ᵀ j i) ≤
          ∑ i, (absPrice A i j+absPrice A j i) :=
        Finset.sum_le_sum (fun i _ => continuedPath_price_le side A i j)
      _ = (∑ i, absPrice A i j)+(∑ i, absPrice A j i) := Finset.sum_add_distrib
      _ ≤ 2*b := by
        have h := hA.2 j
        rw [absPrice_transposePath] at h
        simp only [Matrix.transpose_apply] at h
        linarith [hA.1 j]

end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.continuedPath_signed
#print axioms OriginalActualCompletePathMatrix948.continuedPath_price_le
#print axioms OriginalActualCompletePathMatrix948.continuedPathBoth
