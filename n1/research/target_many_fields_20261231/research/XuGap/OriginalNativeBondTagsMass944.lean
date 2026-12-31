import XuGap.OriginalNativeBondNoise944

/-! The real original P/A block law averages the actual common finite
physical tag outcomes, with their true joint conditional probabilities.
No row chooses a tag independently. -/
namespace XuGap
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1200000
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Config linkMeasure)
noncomputable section

def originalNativeBondWithTags944 {τ:Type} [Fintype τ] {n m:ℕ}
    (y:ℝ) (w:Config n→τ→ℝ) (Q:Config n→τ→Config m) (U:Config n) (V:Config m):ℝ:=
  ∑ t,w U t*originalNativeBondProduct944 m y (Q U t) V

theorem originalNativeBondWithTagsPositive944 {τ:Type} [Fintype τ] {n m:ℕ}
    (y:ℝ) (hy:0≤y) (w:Config n→τ→ℝ) (Q:Config n→τ→Config m)
    (hw:∀ U t,0≤w U t) (U:Config n) (V:Config m):
    0≤originalNativeBondWithTags944 y w Q U V:=by
  unfold originalNativeBondWithTags944 originalNativeBondProduct944
  exact Finset.sum_nonneg fun t _=>mul_nonneg (hw U t) (Finset.prod_nonneg fun b _=>
    (originalNativeBondDensityPositive944 y hy (Q U t b) (V b)).le)

theorem originalNativeBondWithTagsUnit944 {τ:Type} [Fintype τ] {n m:ℕ}
    (y:ℝ) (hy:0≤y) (w:Config n→τ→ℝ) (Q:Config n→τ→Config m)
    (hw:∀ U,∑ t,w U t=1) (U:Config n):
    (∫ V:Config m,originalNativeBondWithTags944 y w Q U V ∂linkMeasure m)=1:=by
  unfold originalNativeBondWithTags944
  have hi(t:τ):Integrable (fun V:Config m=>originalNativeBondProduct944 m y (Q U t) V)
      (linkMeasure m):=by
    by_contra hh
    have e:=originalNativeBondProductUnit944 m y hy (Q U t)
    rw [integral_undef hh] at e
    exact zero_ne_one e
  rw [integral_finset_sum Finset.univ (fun t _=>(hi t).const_mul (w U t))]
  simp_rw [integral_const_mul,originalNativeBondProductUnit944 m y hy,mul_one]
  exact hw U

/-- One branch occurrence per physical tag. Conditional choice
likelihoods may depend on the earlier shared selected frame. -/
theorem originalNativeTagConditionalUnit944 {τ η:Type} [Fintype τ] [Fintype η]
    (p:τ→ℝ) (q:τ→η→ℝ) (hp:∑ t,p t=1) (hq:∀ t,∑ e,q t e=1):
    ∑ z:τ×η,p z.1*q z.1 z.2=1:=by
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,hq,mul_one]
  exact hp

#print axioms originalNativeBondWithTagsPositive944
#print axioms originalNativeBondWithTagsUnit944
#print axioms originalNativeTagConditionalUnit944
end
end XuGap
