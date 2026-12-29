import XuGap.ActualOriginalShortAffineNoiseAmplitude
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {i k:Type} [Fintype i]
/-- Actual Short Lemma2 item4 scaled physical curvature bound:
retain the literal affine gZ in both actual and restoring reference.
The only difference of their linear fine-link reads is aBar−aLin.
A true quadratic clover/plaquette/transport remainder at the realized
noise point, together with the actual window mean bound, yields
√βq times the error ≤ poly·t, not the spurious (g/t) error caused by
discarding the linear noise. Local analytic curvature remainder
and actual guard conditions are explicit original inputs. -/
theorem actualOriginalShortPhysicalCurlNoiseBound
    (copy aBar aLin Z:i→ℝ) (d:Matrix k i ℝ) (curv:k→ℝ)
    (g t tail CMean CLine CCurv βroot P:ℝ)
    (ht:0≤t) (hTail:0≤tail) (hMean:0≤CMean) (hLine:0≤CLine)
    (hCurv:0≤CCurv) (hβ:0≤βroot) (hβt:βroot*t≤P)
    (hM:∀ j,|aBar j-aLin j|≤CMean*t*(t+tail))
    (hD:∀ j,∑ l,|d j l|≤CLine)
    (hC:∀ j,|curv j-d.mulVec (copy+aBar+g • Z) j|≤CCurv*t^2)
    (j:k):
    |βroot*curv j-βroot*d.mulVec (copy+aLin+g • Z) j|≤
      P*(CCurv*t+CLine*CMean*(t+tail)):=by
  have hdiff:(copy+aBar+g • Z)-(copy+aLin+g • Z)=aBar-aLin:=by abel
  have hLn:CMean*t*(t+tail)≥0:=mul_nonneg (mul_nonneg hMean ht) (add_nonneg ht hTail)
  have hML:∀ l,|(aBar-aLin) l|≤CMean*t*(t+tail):=hM
  have hread:=actualOriginalShortRowBound d (aBar-aLin) CLine _ hLn hD hML j
  have hdiffj:d.mulVec (copy+aBar+g • Z) j-d.mulVec (copy+aLin+g • Z) j=d.mulVec (aBar-aLin) j:=by
    have he:=congrFun (congrArg d.mulVec hdiff) j
    simpa only [Matrix.mulVec_sub,Pi.sub_apply] using he
  have hr:|curv j-d.mulVec (copy+aLin+g • Z) j|≤CCurv*t^2+CLine*(CMean*t*(t+tail)):=by
    have eq:curv j-d.mulVec (copy+aLin+g • Z) j=
      (curv j-d.mulVec (copy+aBar+g • Z) j)+d.mulVec (aBar-aLin) j:=by rw [←hdiffj];ring
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add (hC j) hread)
  rw [←mul_sub,abs_mul,abs_of_nonneg hβ]
  refine (mul_le_mul_of_nonneg_left hr hβ).trans ?_
  have hn:0≤CCurv*t+CLine*CMean*(t+tail):=
    add_nonneg (mul_nonneg hCurv ht) (mul_nonneg (mul_nonneg hLine hMean) (add_nonneg ht hTail))
  calc
    _=(βroot*t)*(CCurv*t+CLine*CMean*(t+tail)):=by ring
    _≤_:=mul_le_mul_of_nonneg_right hβt hn
#print axioms actualOriginalShortPhysicalCurlNoiseBound
end
end XuGap
