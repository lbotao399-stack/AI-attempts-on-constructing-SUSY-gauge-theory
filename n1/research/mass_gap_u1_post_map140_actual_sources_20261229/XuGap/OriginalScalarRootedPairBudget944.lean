import XuGap.OriginalScalarPairDifference944
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The original joint radius w_a(d(o,q)+d(o,r)) is retained, not
its potentially larger product of separate radial weights at long
length. Small-radius bounds may use the product. The one-anchor
contraction uses the actual zero ordinary moment on each pair. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {I Q:Type*} [Fintype I] [Fintype Q]
def originalScalarCombinedCost944 (w K:Q→Q→ℝ):ℝ:=∑ q,∑ r,|K q r| *w q r

theorem originalScalarCombinedPairBudget944 (c u:I→ℝ) (w:Q→Q→ℝ)
    (x y:I→Q→ℝ) (x0 y0:Q→ℝ) (hzero:∑ i,c i=0) (hw:∀ q r,0≤w q r)
    (C:ℝ) (hrow:∀ i,originalScalarCombinedCost944 w
      (fun q r=>x i q*y i r-x0 q*y0 r)≤C*u i):
    originalScalarCombinedCost944 w (fun q r=>∑ i,c i*(x i q*y i r))≤
      C*(∑ i,|c i| *u i):=by
  unfold originalScalarCombinedCost944
  simp_rw [originalScalarOrdinaryMomentPair944 c x y x0 y0 hzero]
  calc
    _≤∑ q,∑ r,∑ i,|c i*(x i q*y i r-x0 q*y0 r)| *w q r:=by
      apply Finset.sum_le_sum; intro q hq
      apply Finset.sum_le_sum; intro r hr
      rw [←Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (hw q r)
      simpa only [Real.norm_eq_abs] using (norm_sum_le Finset.univ (fun i:I=>c i*(x i q*y i r-x0 q*y0 r)))
    _=∑ i,|c i| *originalScalarCombinedCost944 w (fun q r=>x i q*y i r-x0 q*y0 r):=by
      unfold originalScalarCombinedCost944
      simp only [abs_mul,Finset.mul_sum,mul_assoc]
      calc
        _=∑ q:Q,∑ i:I,∑ r:Q,|c i| *(|x i q*y i r-x0 q*y0 r| *w q r):=
          Finset.sum_congr rfl fun _ _=>Finset.sum_comm
        _=∑ i:I,∑ q:Q,∑ r:Q,|c i| *(|x i q*y i r-x0 q*y0 r| *w q r):=Finset.sum_comm
    _≤∑ i,|c i| *(C*u i):=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
    _=C*(∑ i,|c i| *u i):=by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

omit [Fintype I] in
theorem originalScalarCombinedProductMajorant944 (w:Q→Q→ℝ) (v:Q→ℝ) (K:Q→Q→ℝ)
    (hw:∀ q r,w q r≤v q*v r):
    originalScalarCombinedCost944 w K≤originalCurvaturePairCost944 v K:=by
  unfold originalScalarCombinedCost944 originalCurvaturePairCost944
  exact Finset.sum_le_sum fun q _=>Finset.sum_le_sum fun r _=>mul_le_mul_of_nonneg_left (hw q r) (abs_nonneg _)

omit [Fintype I] [Fintype Q] in
theorem originalScalarRadiusLarge944 (a L R t:ℝ) (ha:0≤a) (hR:1≤R) (hL:L=R^2) (ht:R≤t):
    (1+t/L)*Real.exp (a*(t/L))≤(2/R)*((1+t)*Real.exp (a*t)):=by
  have hR0:0<R:=by linarith
  have htNonneg:0≤t:=by linarith
  have hL0:0<L:=by rw [hL]; positivity
  have hL1:1≤L:=by rw [hL]; nlinarith
  have htl:t/L≤t:=div_le_self (by linarith) hL1
  have hre:R≤L:=by rw [hL]; nlinarith
  have hh:t/L≤t/R:=div_le_div_of_nonneg_left (by linarith) hR0 hre
  have hlin:1+t/L≤(2/R)*(1+t):=by
    have ht1:1≤t/R:=(le_div_iff₀ hR0).2 (by simpa using ht)
    have hd:(2/R)*(1+t)=2/R+2*(t/R):=by ring
    rw [hd]
    linarith [show 0≤2/R by positivity]
  calc
    _≤((2/R)*(1+t))*Real.exp (a*(t/L)):=mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
    _≤((2/R)*(1+t))*Real.exp (a*t):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htl ha)) (by positivity)
    _=_:=by ring

omit [Fintype I] [Fintype Q] in
theorem originalScalarRadiusSmall944 (a L R t C:ℝ) (ha:0≤a) (hR:1≤R) (hL:L=R^2)
    (ht0:0≤t) (ht:t≤R) (hC:0≤C):
    C*t/L^5≤(C/(L^4*R))*((1+t)*Real.exp (a*t)):=by
  have hR0:0<R:=by linarith
  have htNonneg:0≤t:=by linarith
  have hL0:0<L:=by rw [hL]; positivity
  have he:1≤Real.exp (a*t):=by simpa using Real.exp_le_exp.mpr (mul_nonneg ha ht0)
  have hwt:1≤(1+t)*Real.exp (a*t):=by nlinarith [mul_nonneg ht0 (Real.exp_nonneg (a*t))]
  calc
    _≤C*R/L^5:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC) (by positivity)
    _=C/(L^4*R):=by rw [hL]; field_simp; ring
    _≤_:=le_mul_of_one_le_right (by positivity) hwt

#print axioms originalScalarCombinedPairBudget944
#print axioms originalScalarCombinedProductMajorant944
#print axioms originalScalarRadiusLarge944
#print axioms originalScalarRadiusSmall944
end
end XuGap
