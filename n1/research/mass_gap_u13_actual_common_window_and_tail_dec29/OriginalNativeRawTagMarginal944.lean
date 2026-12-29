import XuGap.OriginalNativeBondTagsMass944

/-! Exact original finite raw tag marginal: when a later unmarked
choice is absent from the retained observable and its actual
conditional probabilities sum to one for each earlier value, it
can be removed without changing the earlier shared tag. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {τ η:Type*} [Fintype τ] [Fintype η]

theorem originalRawTagMarginal944
    (p:τ→ℝ) (q:τ→η→ℝ) (hq:∀ t,∑ e,q t e=1)
    (f:τ→ℂ):
    (∑ z:τ×η,f z.1*(p z.1:ℂ)*(q z.1 z.2:ℂ))=
      ∑ t:τ,f t*(p t:ℂ) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Prod.fst,Prod.snd]
  rw [←Finset.mul_sum,←Complex.ofReal_sum,hq,Complex.ofReal_one,mul_one]

theorem originalRawTagCommonMarginal944
    {ηP:Type*} [Fintype ηP]
    (p:τ→ℝ) (qA:τ→η→ℝ) (qP:τ→ηP→ℝ)
    (hA:∀ t,∑ e,qA t e=1) (hP:∀ t,∑ e,qP t e=1) (f:τ→ℂ):
    (∑ z:τ×η,f z.1*(p z.1:ℂ)*(qA z.1 z.2:ℂ))=
      ∑ z:τ×ηP,f z.1*(p z.1:ℂ)*(qP z.1 z.2:ℂ) := by
  rw [originalRawTagMarginal944 p qA hA f,originalRawTagMarginal944 p qP hP f]

#print axioms originalRawTagMarginal944
#print axioms originalRawTagCommonMarginal944
end
end XuGap
