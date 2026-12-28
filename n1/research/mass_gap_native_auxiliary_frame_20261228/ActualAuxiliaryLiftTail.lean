import Mathlib
namespace XuGap.ActualAuxiliaryLiftTail
noncomputable section
variable {L A:Type*} [NormedAddCommGroup A] [CompleteSpace A]

/-- Actual common-lift subtraction pays only unmatched long paths;
both original sums stay absolutely convergent, so no conditional
reordering or termwise division by a vacuum amplitude. -/
theorem common_lift_tail (f g:L→A) (k len:L→ℝ) (a R:ℝ)
    (ha:0<a) (_hR:0≤R) (hk:∀ r,0≤k r)
    (hlen:∀ r,0≤len r)
    (hf:∀ r,‖f r‖≤k r) (hg:∀ r,‖g r‖≤k r)
    (hshort:∀ r,len r<R → f r=g r)
    (hK:Summable (fun r=>Real.exp (a*len r)*k r)) :
    ‖(∑' r:L,f r)-(∑' r:L,g r)‖≤
      2*Real.exp (-a*R)*(∑' r:L,Real.exp (a*len r)*k r) := by
  have hsum : Summable k := Summable.of_nonneg_of_le hk
    (fun r=>by
      have h : 1≤Real.exp (a*len r):=Real.one_le_exp (mul_nonneg ha.le (hlen r))
      simpa using mul_le_mul_of_nonneg_right h (hk r)) hK
  have hsf : Summable f := Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hf hsum)
  have hsg : Summable g := Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hg hsum)
  have hbound (r:L) : ‖f r-g r‖≤(2*Real.exp (-a*R))*(Real.exp (a*len r)*k r) := by
    by_cases hs:len r<R
    · rw [hshort r hs,sub_self,norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_nonneg _) (hk r))
    · have hh:1≤Real.exp (-a*R)*Real.exp (a*len r) := by
        rw [←Real.exp_add]
        exact Real.one_le_exp (by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr (le_of_not_gt hs))])
      calc
        _≤‖f r‖+‖g r‖:=norm_sub_le _ _
        _≤2*k r:=by linarith [hf r,hg r]
        _≤_:=by
          have h:=mul_le_mul_of_nonneg_right hh (mul_nonneg (by norm_num:0≤(2:ℝ)) (hk r))
          convert h using 1 <;> ring
  have hsum' : Summable (fun r=>‖f r-g r‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hbound (hK.mul_left _)
  rw [←hsf.tsum_sub hsg]
  calc
    _≤∑' r:L,‖f r-g r‖:=norm_tsum_le_tsum_norm hsum'
    _≤∑' r:L,(2*Real.exp (-a*R))*(Real.exp (a*len r)*k r):=hsum'.tsum_le_tsum hbound (hK.mul_left _)
    _=_:=by rw [tsum_mul_left]

#print axioms common_lift_tail
end
end XuGap.ActualAuxiliaryLiftTail
