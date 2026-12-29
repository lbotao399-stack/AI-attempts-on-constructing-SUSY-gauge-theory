import XuGap.ActualOriginalShortWindowMeanBound
namespace XuGap
noncomputable section
/-- Original physical weak affine link input aBar+gZ with copied
coarse field. The Gaussian fluctuation is part of the input, not an
error. Exact mean remainder and g≤Ct yield the actual local bound
t·poly(1+|Z|), at the same realized noise value. -/
theorem actualOriginalShortAffineNoiseAmplitude {i:Type}
    (copy aBar aLin Z:i→ℝ) (g t cCopy cLin cErr cNoise:ℝ)
    (ht:0≤t) (ht1:t≤1) (hg:0≤g) (hgt:g≤cNoise*t)
    (hCopy:∀ k,|copy k|≤cCopy*t) (hLin:∀ k,|aLin k|≤cLin*t)
    (hErr:∀ k,|aBar k-aLin k|≤cErr*t^2) (hcErr:0≤cErr)
    (k:i):
    |copy k+aBar k+g*Z k|≤t*(cCopy+cLin+cErr+cNoise*|Z k|):=by
  have he:copy k+aBar k+g*Z k=copy k+aLin k+(aBar k-aLin k)+g*Z k:=by ring
  rw [he]
  calc
    _≤|copy k+aLin k+(aBar k-aLin k)|+|g*Z k|:=abs_add_le _ _
    _≤|copy k+aLin k|+|aBar k-aLin k|+|g*Z k|:=add_le_add_right (abs_add_le _ _) _
    _≤|copy k|+|aLin k|+|aBar k-aLin k|+|g*Z k|:=add_le_add_right (add_le_add_right (abs_add_le _ _) _) _
    _≤cCopy*t+cLin*t+cErr*t^2+g*|Z k|:=by
      rw [abs_mul,abs_of_nonneg hg]
      exact add_le_add_right (add_le_add (add_le_add (hCopy k) (hLin k)) (hErr k)) _
    _≤cCopy*t+cLin*t+cErr*t+(cNoise*t)*|Z k|:=by
      have h:t^2≤t:=by nlinarith
      exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left h hcErr) _) (mul_le_mul_of_nonneg_right hgt (abs_nonneg _))
    _=_:=by ring
#print axioms actualOriginalShortAffineNoiseAmplitude
end
end XuGap
