import XuGap.ActualOriginalShortMatrixRowBudget
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {p b i:Type} [Fintype p] [Fintype i]
/-- Original (10.15) actual linear coefficient, direct curvature
derivative dV, transported derivative LF*dV, and rooted tangent
−√κ QV. Keep the same channel conventions and no-seed branch. -/
def actualOriginalShortAffineLinearRows
    (cF cN:ℝ) (dV:Matrix p i ℝ) (LF:Matrix p p ℝ) (QV:Matrix b i ℝ):
    Matrix (p⊕(p⊕b)) i ℝ:=
  fun k l=>Sum.elim (fun x=>cF*dV x l)
    (Sum.elim (fun x=>(LF*dV) x l) (fun x=>-cN*QV x l)) k
/-- Actual first weak change of (10.15) linear coefficient on
the retained physical local list: the only product is original
transport times curvature derivative. Bound actual row change of
both factors; no separate fitted linear row or volume count. -/
theorem actualOriginalShortAffineLinearRowsBound
    (cF cN:ℝ) (dV dV0:Matrix p i ℝ) (LF LF0:Matrix p p ℝ) (QV QV0:Matrix b i ℝ)
    (t δF δN δLF cLF cF0:ℝ)
    (ht:0≤t) (hδF:0≤δF) (hδN:0≤δN) (hδLF:0≤δLF)
    (hcLF:0≤cLF) (hcF0:0≤cF0)
    (hdV:∀ k,∑ l,|(dV-dV0) k l|≤δF*t)
    (hQV:∀ k,∑ l,|(QV-QV0) k l|≤δN*t)
    (hdV0:∀ k,∑ l,|dV0 k l|≤cF0)
    (hLF:∀ k,∑ l,|LF k l|≤cLF)
    (hLFd:∀ k,∑ l,|(LF-LF0) k l|≤δLF*t)
    (k:p⊕(p⊕b)):
    ∑ l,|(actualOriginalShortAffineLinearRows cF cN dV LF QV-
      actualOriginalShortAffineLinearRows cF cN dV0 LF0 QV0) k l|≤
      (|cF| * δF+δLF*cF0+cLF*δF+|cN| * δN)*t:=by
  rcases k with k|(k|k)
  · simp only [actualOriginalShortAffineLinearRows,Matrix.sub_apply,Sum.elim_inl,←mul_sub,abs_mul]
    rw [←Finset.mul_sum]
    have hh:=mul_le_mul_of_nonneg_left (hdV k) (abs_nonneg cF)
    simp only [Matrix.sub_apply] at hh
    nlinarith [mul_nonneg (mul_nonneg hδLF hcF0) ht,mul_nonneg (mul_nonneg hcLF hδF) ht,mul_nonneg (mul_nonneg (abs_nonneg cN) hδN) ht]
  · simp only [actualOriginalShortAffineLinearRows,Matrix.sub_apply,Sum.elim_inr,Sum.elim_inl]
    have hh:=actualOriginalShortMatrixRowDifference LF LF0 dV dV0 cLF δLF cF0 δF t ht hcF0 hδF hLF hLFd hdV0 hdV k
    simp only [Matrix.sub_apply] at hh
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg cF) hδF) ht,mul_nonneg (mul_nonneg (abs_nonneg cN) hδN) ht]
  · simp only [actualOriginalShortAffineLinearRows,Matrix.sub_apply,Sum.elim_inr,←mul_sub,abs_mul,abs_neg]
    rw [←Finset.mul_sum]
    have hh:=mul_le_mul_of_nonneg_left (hQV k) (abs_nonneg cN)
    simp only [Matrix.sub_apply] at hh
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg cF) hδF) ht,mul_nonneg (mul_nonneg hδLF hcF0) ht,mul_nonneg (mul_nonneg hcLF hδF) ht]
/-- Active coordinate projection on the actual fixed geometry deletes
columns only. No differentiation or change of hard active tests. -/
theorem actualOriginalShortActiveRowDeletion
    {a:Type} (L:Matrix a i ℝ) (mask:i→ℝ) (hmask:∀ k,|mask k|≤1) (k:a):
    ∑ l,|L k l*mask l|≤∑ l,|L k l|:=by
  apply Finset.sum_le_sum
  intro l _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hmask l)
#print axioms actualOriginalShortAffineLinearRowsBound
#print axioms actualOriginalShortActiveRowDeletion
end
end XuGap
