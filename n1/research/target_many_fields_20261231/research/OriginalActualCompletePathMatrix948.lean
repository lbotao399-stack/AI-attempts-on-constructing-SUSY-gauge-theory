import OriginalActualRectangularThreeListContraction948
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix

namespace OriginalActualCompletePathMatrix948

/-- A genuine finite truncation of the complete connected coefficient source.
Different path/determining-support occurrences with the same endpoints are
retained as separate labels. Weight is the actual pre-absolute path price. -/
structure PathMatrix (m n : Type) where
  Path : m → n → Type
  finite : ∀ i j, Fintype (Path i j)
  coef : ∀ i j, Path i j → ℂ
  weight : ∀ i j, Path i j → ℝ
  weight_nonneg : ∀ i j t, 0 ≤ weight i j t

variable {l m n : Type}

noncomputable def signed (A : PathMatrix m n) : Matrix m n ℂ := fun i j => by
  letI := A.finite i j
  exact ∑ t, A.coef i j t

noncomputable def absPrice (A : PathMatrix m n) : Matrix m n ℝ := fun i j => by
  letI := A.finite i j
  exact ∑ t, ‖A.coef i j t‖ * A.weight i j t

theorem absPrice_nonneg (A : PathMatrix m n) (i : m) (j : n) : 0 ≤ absPrice A i j := by
  unfold absPrice
  exact Finset.sum_nonneg (fun t _ => mul_nonneg (norm_nonneg _) (A.weight_nonneg i j t))

/-- Literal ordered path multiplication: a physical intermediate coordinate
and both complete path occurrences are retained. The length-weight price
uses the sum of their lengths, before any support overlap reduction. -/
noncomputable def mulPath [Fintype m] (A : PathMatrix l m) (B : PathMatrix m n) :
    PathMatrix l n where
  Path i j := Σ k : m, A.Path i k × B.Path k j
  finite i j := by
    letI : ∀ k : m, Fintype (A.Path i k) := fun k => A.finite i k
    letI : ∀ k : m, Fintype (B.Path k j) := fun k => B.finite k j
    infer_instance
  coef i j t := A.coef i t.1 t.2.1 * B.coef t.1 j t.2.2
  weight i j t := A.weight i t.1 t.2.1 * B.weight t.1 j t.2.2
  weight_nonneg i j t := mul_nonneg (A.weight_nonneg i t.1 t.2.1) (B.weight_nonneg t.1 j t.2.2)

theorem signed_mulPath [Fintype m] (A : PathMatrix l m) (B : PathMatrix m n) :
    signed (mulPath A B) = signed A * signed B := by
  ext i j
  letI : ∀ k : m, Fintype (A.Path i k) := fun k => A.finite i k
  letI : ∀ k : m, Fintype (B.Path k j) := fun k => B.finite k j
  simp only [signed, mulPath, Matrix.mul_apply]
  change (∑ x : Σ k:m, A.Path i k × B.Path k j, A.coef i x.1 x.2.1 * B.coef x.1 j x.2.2) = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]

/-- This is the complete PATH price, not abs of the signed matrix. -/
theorem absPrice_mulPath [Fintype m] (A : PathMatrix l m) (B : PathMatrix m n) :
    absPrice (mulPath A B) = absPrice A * absPrice B := by
  ext i j
  letI : ∀ k : m, Fintype (A.Path i k) := fun k => A.finite i k
  letI : ∀ k : m, Fintype (B.Path k j) := fun k => B.finite k j
  simp only [absPrice, mulPath, Matrix.mul_apply]
  change (∑ x : Σ k:m, A.Path i k × B.Path k j, ‖A.coef i x.1 x.2.1 * B.coef x.1 j x.2.2‖ * (A.weight i x.1 x.2.1 * B.weight x.1 j x.2.2)) = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [norm_mul]
  ring

noncomputable def transposePath (A : PathMatrix m n) : PathMatrix n m where
  Path j i := A.Path i j
  finite j i := A.finite i j
  coef j i := A.coef i j
  weight j i := A.weight i j
  weight_nonneg j i := A.weight_nonneg i j

theorem signed_transposePath (A : PathMatrix m n) :
    signed (transposePath A) = (signed A)ᵀ := rfl

theorem absPrice_transposePath (A : PathMatrix m n) :
    absPrice (transposePath A) = (absPrice A)ᵀ := rfl

/-- Keep both source branches separate, even when their numeric endpoints agree. -/
noncomputable def addPath (A B : PathMatrix m n) : PathMatrix m n where
  Path i j := Sum (A.Path i j) (B.Path i j)
  finite i j := by
    letI := A.finite i j
    letI := B.finite i j
    infer_instance
  coef i j := Sum.elim (A.coef i j) (B.coef i j)
  weight i j := Sum.elim (A.weight i j) (B.weight i j)
  weight_nonneg i j t := by
    cases t with
    | inl t => exact A.weight_nonneg i j t
    | inr t => exact B.weight_nonneg i j t

noncomputable def scalePath (z : ℂ) (A : PathMatrix m n) : PathMatrix m n where
  Path := A.Path
  finite := A.finite
  coef i j t := z*A.coef i j t
  weight := A.weight
  weight_nonneg := A.weight_nonneg

theorem signed_addPath (A B : PathMatrix m n) :
    signed (addPath A B) = signed A+signed B := by
  ext i j
  letI := A.finite i j
  letI := B.finite i j
  simp only [signed, addPath, Matrix.add_apply]
  change (∑ x : Sum (A.Path i j) (B.Path i j), Sum.elim (A.coef i j) (B.coef i j) x) = _
  simp [Fintype.sum_sum_type]

theorem absPrice_addPath (A B : PathMatrix m n) :
    absPrice (addPath A B) = absPrice A+absPrice B := by
  ext i j
  letI := A.finite i j
  letI := B.finite i j
  simp only [absPrice, addPath, Matrix.add_apply]
  change (∑ x : Sum (A.Path i j) (B.Path i j), ‖Sum.elim (A.coef i j) (B.coef i j) x‖ * Sum.elim (A.weight i j) (B.weight i j) x) = _
  simp [Fintype.sum_sum_type]

theorem signed_scalePath (z : ℂ) (A : PathMatrix m n) :
    signed (scalePath z A) = z • signed A := by
  ext i j
  letI := A.finite i j
  simp [signed, scalePath, Finset.mul_sum]
  rfl

theorem absPrice_scalePath (z : ℂ) (A : PathMatrix m n) :
    absPrice (scalePath z A) = ‖z‖ • absPrice A := by
  ext i j
  letI := A.finite i j
  simp [absPrice, scalePath, Finset.mul_sum, mul_assoc]
  rfl

/-- The actual two orientations of a same-block pair are distinct
complete labels, weighted 1/2 and −1/2 before absolute values. -/
noncomputable def antiPath (A : PathMatrix m m) : PathMatrix m m :=
  addPath (scalePath (1/2) A) (scalePath (-1/2) (transposePath A))

theorem antiPath_absPrice (A : PathMatrix m m) :
    absPrice (antiPath A) = (1/2:ℝ) • absPrice A + (1/2:ℝ) • (absPrice A)ᵀ := by
  unfold antiPath
  rw [absPrice_addPath, absPrice_scalePath, absPrice_scalePath, absPrice_transposePath]
  norm_num [norm_div]

end OriginalActualCompletePathMatrix948

#print axioms OriginalActualCompletePathMatrix948.signed_mulPath
#print axioms OriginalActualCompletePathMatrix948.absPrice_mulPath
#print axioms OriginalActualCompletePathMatrix948.absPrice_transposePath
#print axioms OriginalActualCompletePathMatrix948.absPrice_addPath
#print axioms OriginalActualCompletePathMatrix948.absPrice_scalePath
#print axioms OriginalActualCompletePathMatrix948.antiPath_absPrice
