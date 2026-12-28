import XuGap.NativeSchurRowCol947
namespace XuGap.ActualNativePatchComparison
noncomputable section
open scoped BigOperators
open XuGap.NativeSchurRowCol947
variable {I D V:Type*} [Fintype I] [Fintype D] [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem norm_sub_sq (a b:V) : ‖a-b‖^2≤2*(‖a‖^2+‖b‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (‖a‖-‖b‖)])

omit [NormedSpace ℝ V] in
theorem norm_add_sq (a b:V) : ‖a+b‖^2≤2*(‖a‖^2+‖b‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖a‖-‖b‖)])

/-- Only columns with nonzero supported spinors need be controlled:
the comparison kernel may be a genuine right-cut local difference. -/
theorem supported_operator_compare (K F C:I→I→V→L[ℝ] V) (v:I→V)
    (e:ℝ) (he:0≤e) (hC:∀ x y,C x y (v y)=F x y (v y)-K x y (v y))
    (hr:∀ x,∑ y,‖C x y‖≤e) (hc:∀ y,∑ x,‖C x y‖≤e) :
    ∑ x:I,‖∑ y:I,F x y (v y)‖^2≤
      2*(∑ x:I,‖∑ y:I,K x y (v y)‖^2)+2*e^2*(∑ x:I,‖v x‖^2) := by
  have h (x:I) : (∑ y:I,F x y (v y))=(∑ y:I,K x y (v y))+(∑ y:I,C x y (v y)):=by
    simp_rw [hC,Finset.sum_sub_distrib]
    abel
  calc
    _≤∑ x:I,2*(‖∑ y:I,K x y (v y)‖^2+‖∑ y:I,C x y (v y)‖^2):=by
      apply Finset.sum_le_sum; intro x hx; rw [h]; exact norm_add_sq _ _
    _≤_:=by
      simp only [←Finset.mul_sum,Finset.sum_add_distrib]
      linarith only [block_schur_energy C v e he hr hc]

theorem supported_gradient_compare (U:D→I→V→L[ℝ]V) (s:D→I→I) (v:I→V)
    (e:ℝ) (_he:0≤e) (hs:∀ μ,Function.Bijective (s μ))
    (hU:∀ μ x,‖U μ x (v (s μ x))-v (s μ x)‖≤e*‖v (s μ x)‖) :
    ∑ μ:D,∑ x:I,‖U μ x (v (s μ x))-v x‖^2≤
      2*(∑ μ:D,∑ x:I,‖v (s μ x)-v x‖^2)+
      2*(Fintype.card D:ℝ)*e^2*(∑ x:I,‖v x‖^2) := by
  have hshift (μ:D) : ∑ x:I,‖v (s μ x)‖^2=∑ x:I,‖v x‖^2 :=
    Fintype.sum_equiv (Equiv.ofBijective (s μ) (hs μ)) _ _ (fun _=>rfl)
  calc
    _≤∑ μ:D,∑ x:I,2*(‖v (s μ x)-v x‖^2+e^2*‖v (s μ x)‖^2):=by
      apply Finset.sum_le_sum; intro μ hμ
      apply Finset.sum_le_sum; intro x hx
      have heq : U μ x (v (s μ x))-v x=(v (s μ x)-v x)+(U μ x (v (s μ x))-v (s μ x)):=by abel
      rw [heq]
      refine (norm_add_sq _ _).trans ?_
      have h := pow_le_pow_left₀ (norm_nonneg _) (hU μ x) 2
      rw [mul_pow] at h
      nlinarith only [h]
    _=_:=by simp only [←Finset.mul_sum,Finset.sum_add_distrib,hshift,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]; ring

#print axioms norm_sub_sq
#print axioms norm_add_sq
#print axioms supported_operator_compare
#print axioms supported_gradient_compare
end
end XuGap.ActualNativePatchComparison
