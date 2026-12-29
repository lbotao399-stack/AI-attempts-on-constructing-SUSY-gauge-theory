import XuGap.ActualOriginalShortFullOffsetBound
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {i j k:Type} [Fintype j] [Fintype k]
/-- Literal absolute row multiplication budget. Matrix product costs
only actual two row sums, not the number of lattice coordinates. -/
theorem actualOriginalShortMatrixRowBudget (M:Matrix i j ℝ) (N:Matrix j k ℝ)
    (a b:ℝ) (hb:0≤b)
    (hM:∀ x,∑ y,|M x y|≤a) (hN:∀ y,∑ z,|N y z|≤b) (x:i):
    ∑ z,|(M*N) x z|≤a*b:=by
  calc
    _≤∑ z,∑ y,|M x y| * |N y z|:=by
      apply Finset.sum_le_sum
      intro z _
      simpa only [Matrix.mul_apply,abs_mul] using Finset.abs_sum_le_sum_abs (fun y=>M x y*N y z) Finset.univ
    _=∑ y,|M x y| * (∑ z,|N y z|):=by rw [Finset.sum_comm];simp_rw [Finset.mul_sum]
    _≤∑ y,|M x y| * b:=Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (hN y) (abs_nonneg _))
    _=(∑ y,|M x y|)*b:=by rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (hM x) hb
/-- Actual curved-row product difference retains one literal row
replacement, not a fitted or volume-counted derivative. -/
theorem actualOriginalShortMatrixRowDifference
    (M M0:Matrix i j ℝ) (N N0:Matrix j k ℝ)
    (a da b0 db t:ℝ) (ht:0≤t) (hb:0≤b0) (hdb:0≤db)
    (hM:∀ x,∑ y,|M x y|≤a)
    (hMd:∀ x,∑ y,|(M-M0) x y|≤da*t)
    (hN0:∀ y,∑ z,|N0 y z|≤b0)
    (hNd:∀ y,∑ z,|(N-N0) y z|≤db*t)
    (x:i):
    ∑ z,|(M*N-M0*N0) x z|≤(da*b0+a*db)*t:=by
  have h:(M*N-M0*N0)=(M-M0)*N0+M*(N-N0):=by
    rw [Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [h]
  have h1:=actualOriginalShortMatrixRowBudget (M-M0) N0 (da*t) b0 hb hMd hN0 x
  have h2:=actualOriginalShortMatrixRowBudget M (N-N0) a (db*t) (mul_nonneg hdb ht) hM hNd x
  calc
    _≤∑ z,(|((M-M0)*N0) x z|+|(M*(N-N0)) x z|):=by
      apply Finset.sum_le_sum
      intro z _
      exact abs_add_le _ _
    _=(∑ z,|((M-M0)*N0) x z|)+(∑ z,|(M*(N-N0)) x z|):=by rw [Finset.sum_add_distrib]
    _≤(da*t)*b0+a*(db*t):=add_le_add h1 h2
    _=_:=by ring
#print axioms actualOriginalShortMatrixRowBudget
#print axioms actualOriginalShortMatrixRowDifference
end
end XuGap
