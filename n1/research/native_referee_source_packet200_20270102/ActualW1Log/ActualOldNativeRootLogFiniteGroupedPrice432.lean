import ActualOldNativeRootLogContourBounds432
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {I Read:Type}
def actualOldNativeRootContourTrace432(A:ActualOldNativeRootContourFamily432 I Read)(lo hi:ℝ)
    (i:I)(p:(A.bank 0).Path i i)(t:ℝ):ℂ:=
  let ζ:=actualOldNativeCompressionContourPoint432 lo hi t
  Matrix.trace ((A.bank ζ).coeff i i ((A.shape ζ).shape i i p))

def actualOldNativeRootContourIntegrand432(A:ActualOldNativeRootContourFamily432 I Read)(lo hi:ℝ)
    (i:I)(p:(A.bank 0).Path i i)(t:ℝ):ℂ:=
  Complex.log (actualOldNativeCompressionContourPoint432 lo hi t)*
    actualOldNativeRootContourTrace432 A lo hi i p t*
    actualOldNativeCompressionContourSpeed432 hi t

def actualOldNativeRootContourTraceDelta432(raw flat:ActualOldNativeRootContourFamily432 I Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi:ℝ)(i:I)(p:(raw.bank 0).Path i i)(t:ℝ):ℂ:=
  actualOldNativeRootContourTrace432 raw lo hi i p t-
    actualOldNativeRootContourTrace432 flat lo hi i (matchPath i p) t

theorem actualOldNativeRootLogGroupedDeltaIntegral432(raw flat:ActualOldNativeRootContourFamily432 I Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi:ℝ)(i:I)(p:(raw.bank 0).Path i i)
    (hr:IntervalIntegrable (actualOldNativeRootContourIntegrand432 raw lo hi i p) volume 0 1)
    (hf:IntervalIntegrable (actualOldNativeRootContourIntegrand432 flat lo hi i (matchPath i p)) volume 0 1):
    actualOldNativeRootLogPathDifference432 raw flat matchPath lo hi i p=
    -(1/2:ℂ)*∫t in (0:ℝ)..1,Complex.log (actualOldNativeCompressionContourPoint432 lo hi t)*
      actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t*
      actualOldNativeCompressionContourSpeed432 hi t:=by
  change -(1/2:ℂ)*(∫t in (0:ℝ)..1,actualOldNativeRootContourIntegrand432 raw lo hi i p t)-
     (-(1/2:ℂ))*(∫t in (0:ℝ)..1,actualOldNativeRootContourIntegrand432 flat lo hi i (matchPath i p) t)=_
  rw [←mul_sub,←intervalIntegral.integral_sub hr hf]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  unfold actualOldNativeRootContourIntegrand432 actualOldNativeRootContourTraceDelta432
  ring

/-- Original grouped diagonal-root log coefficients, absolute only after
the actual full color trace difference on the same ordered root label.
The bound uses a complete weighted pointwise trace-price sum on every
actual contour parameter; no separate max over each label. -/
theorem actualOldNativeRootLogFiniteGroupedPrice432(raw flat:ActualOldNativeRootContourFamily432 I Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi:ℝ)(hlo:0<lo)(hhi:0≤hi)(i:I)(keep:Finset ((raw.bank 0).Path i i))
    (B:ℝ)(hB:0≤B)
    (hr:∀p∈keep,IntervalIntegrable (actualOldNativeRootContourIntegrand432 raw lo hi i p) volume 0 1)
    (hf:∀p∈keep,IntervalIntegrable (actualOldNativeRootContourIntegrand432 flat lo hi i (matchPath i p)) volume 0 1)
    (hPrice:∀t∈Set.Icc (0:ℝ) 1,∑p∈keep,(raw.bank 0).weight i i p*
      ‖actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t‖≤B):
    (∑p∈keep,(raw.bank 0).weight i i p*‖actualOldNativeRootLogPathDifference432 raw flat matchPath lo hi i p‖)≤
      (actualOldNativeContourLogBound432 lo hi*hi/4)*B:=by
  let f:=fun (p:(raw.bank 0).Path i i)(t:ℝ)=>
    Complex.log (actualOldNativeCompressionContourPoint432 lo hi t)*
      actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t*
      actualOldNativeCompressionContourSpeed432 hi t
  let W:=fun p=>(raw.bank 0).weight i i p
  let C:=actualOldNativeContourLogBound432 lo hi
  have hW(p:(raw.bank 0).Path i i):0≤W p:=(raw.bank 0).weight_nonneg i i p
  have hC:0≤C:=by dsimp [C,actualOldNativeContourLogBound432];positivity
  have hInt(p:(raw.bank 0).Path i i)(hp:p∈keep):IntervalIntegrable (f p) volume 0 1:=by
    convert (hr p hp).sub (hf p hp) using 1
    funext t
    unfold f actualOldNativeRootContourIntegrand432 actualOldNativeRootContourTraceDelta432
    ring
  have hNorm(p:(raw.bank 0).Path i i)(hp:p∈keep):IntervalIntegrable (fun t=>W p/2*‖f p t‖) volume 0 1:=
    (hInt p hp).norm.const_mul _
  calc
    (∑p∈keep,W p*‖actualOldNativeRootLogPathDifference432 raw flat matchPath lo hi i p‖)≤
      ∑p∈keep,∫t in (0:ℝ)..1,W p/2*‖f p t‖:=by
        apply Finset.sum_le_sum
        intro p hp
        rw [actualOldNativeRootLogGroupedDeltaIntegral432 raw flat matchPath lo hi i p (hr p hp) (hf p hp)]
        change W p*‖-(1/2:ℂ)*(∫t in (0:ℝ)..1,f p t)‖≤_
        rw [norm_mul,show ‖-(1/2:ℂ)‖=(1/2:ℝ) by norm_num,intervalIntegral.integral_const_mul]
        have h:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=f p) (show (0:ℝ)≤1 by norm_num)
        calc
          _=W p/2*‖∫t in (0:ℝ)..1,f p t‖:=by ring
          _≤_:=mul_le_mul_of_nonneg_left h (div_nonneg (hW p) (by norm_num))
    _=∫t in (0:ℝ)..1,∑p∈keep,W p/2*‖f p t‖:=(intervalIntegral.integral_finsetSum hNorm).symm
    _≤C*hi/4*B:=by
      have hPoint(t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1):
          (∑p∈keep,W p/2*‖f p t‖)≤C*hi/4*B:=by
        calc
          _≤∑p∈keep,(C*hi/4)*(W p*‖actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t‖):=by
            apply Finset.sum_le_sum
            intro p hp
            unfold f
            rw [norm_mul,norm_mul,actualOldNativeContourSpeedNorm432,abs_of_nonneg hhi]
            have hlog:=actualOldNativeContourLogNormBound432 lo hi t hlo hhi
            have ht := mul_le_mul_of_nonneg_right hlog (norm_nonneg (actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t))
            have h1:=mul_le_mul_of_nonneg_right ht (show 0≤hi/2 by positivity)
            calc
              _≤W p/2*(actualOldNativeContourLogBound432 lo hi*
                ‖actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t‖*(hi/2)):=
                  mul_le_mul_of_nonneg_left h1 (div_nonneg (hW p) (by norm_num : (0:ℝ)≤2))
              _=_:=by dsimp [C];ring
          _=C*hi/4*(∑p∈keep,W p*‖actualOldNativeRootContourTraceDelta432 raw flat matchPath lo hi i p t‖):=by rw [Finset.mul_sum]
          _≤_:=mul_le_mul_of_nonneg_left (hPrice t ht) (by positivity)
      have hL:IntervalIntegrable (fun t=>∑p∈keep,W p/2*‖f p t‖) volume 0 1:=by
        have hEq:(∑p∈keep,fun t:ℝ=>W p/2*‖f p t‖)=(fun t:ℝ=>∑p∈keep,W p/2*‖f p t‖):=by
          funext t
          simp only [Finset.sum_apply]
        rw [←hEq]
        exact IntervalIntegrable.sum keep hNorm
      calc
        _≤∫t in (0:ℝ)..1,(C*hi/4*B):=
          intervalIntegral.integral_mono_on (by norm_num) hL (intervalIntegrable_const) hPoint
        _=_:=by simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootLogGroupedDeltaIntegral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootLogFiniteGroupedPrice432
