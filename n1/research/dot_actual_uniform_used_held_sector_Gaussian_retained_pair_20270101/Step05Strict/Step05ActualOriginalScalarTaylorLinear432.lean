import Step05ActualOriginalScalarTaylorOperations432

noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNormalizedTaylorAdd432(f g:ℝ→ℝ)(k:ℕ)
    (hf:ContDiffAt ℝ k f 0)(hg:ContDiffAt ℝ k g 0):
    rawTopNormalizedTaylor432 (f+g) k=rawTopNormalizedTaylor432 f k+rawTopNormalizedTaylor432 g k:=by
  unfold rawTopNormalizedTaylor432
  rw [iteratedDeriv_add hf hg,add_div]

theorem rawTopNormalizedTaylorSub432(f g:ℝ→ℝ)(k:ℕ)
    (hf:ContDiffAt ℝ k f 0)(hg:ContDiffAt ℝ k g 0):
    rawTopNormalizedTaylor432 (f-g) k=rawTopNormalizedTaylor432 f k-rawTopNormalizedTaylor432 g k:=by
  unfold rawTopNormalizedTaylor432
  rw [iteratedDeriv_sub hf hg,sub_div]

theorem rawTopNormalizedTaylorScalar432(f:ℝ→ℝ)(c:ℝ)(k:ℕ)(hf:ContDiffAt ℝ k f 0):
    rawTopNormalizedTaylor432 (fun t=>c*f t) k=c*rawTopNormalizedTaylor432 f k:=by
  unfold rawTopNormalizedTaylor432
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

theorem rawTopNormalizedTaylorSum432 {I:Type} [Fintype I](f:I→ℝ→ℝ)(k:ℕ)
    (hf:∀i,ContDiffAt ℝ k (f i) 0):
    rawTopNormalizedTaylor432 (fun t=>∑i,f i t) k=∑i,rawTopNormalizedTaylor432 (f i) k:=by
  unfold rawTopNormalizedTaylor432
  rw [iteratedDeriv_fun_sum (fun i _=>hf i), div_eq_mul_inv,Finset.sum_mul]
  simp only [div_eq_mul_inv]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNormalizedTaylorAdd432
#print axioms Step17Source.Occupied.Marked.rawTopNormalizedTaylorSub432
#print axioms Step17Source.Occupied.Marked.rawTopNormalizedTaylorScalar432
#print axioms Step17Source.Occupied.Marked.rawTopNormalizedTaylorSum432
