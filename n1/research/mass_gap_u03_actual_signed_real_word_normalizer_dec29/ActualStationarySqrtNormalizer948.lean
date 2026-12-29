import XuGap.ActualStationaryRealNormalizer948
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual positive square-root normalizer of original quaternion
mean, not an independently given analytic inverse or coefficient. -/
noncomputable section
namespace XuGap.ActualStationarySqrtNormalizer948
open Set Filter

def normalizer (f:ℝ→ℝ) (t:ℝ):ℝ:=(Real.sqrt (f t))⁻¹
def normalizerD (f f1:ℝ→ℝ) (t:ℝ):ℝ:= -(f1 t)/(2*(Real.sqrt (f t))^3)

theorem normalizer_deriv (f f1:ℝ→ℝ) (t:ℝ) (hp:0<f t) (hf:HasDerivAt f (f1 t) t):
    HasDerivAt (normalizer f) (normalizerD f f1 t) t:=by
  have hs:Real.sqrt (f t)≠0:=(Real.sqrt_pos.mpr hp).ne'
  have h:=(hf.sqrt hp.ne').inv hs
  convert h using 1
  unfold normalizerD
  calc
    _= -(f1 t)/(2*Real.sqrt (f t)*(Real.sqrt (f t))^2):=by congr 1; ring
    _=_:=by rw [←div_div,neg_div]

theorem actual_sqrt_coefficients (f f1:ℝ→ℝ) (f2 r:ℝ) (hr:0<r)
    (h0:f 0=1) (hp:∀ t∈Ioo (-r) r,0<f t)
    (hf:∀ t∈Ioo (-r) r,HasDerivAt f (f1 t) t)
    (hf1:HasDerivAt f1 f2 0):
    HasDerivAt (normalizer f) (-(f1 0)/2) 0 ∧
    HasDerivAt (normalizerD f f1) (3*(f1 0)^2/4-f2/2) 0 := by
  have hz:(0:ℝ)∈Ioo (-r) r:=⟨by linarith,hr⟩
  have hd:=normalizer_deriv f f1 0 (hp 0 hz) (hf 0 hz)
  have h1:normalizerD f f1 0= -(f1 0)/2:=by unfold normalizerD;rw [h0,Real.sqrt_one];norm_num
  rw [h1] at hd
  refine ⟨hd,?_⟩
  have H:=(((hf 0 hz).sqrt (hp 0 hz).ne').pow 3).const_mul 2
  have hs:2*(Real.sqrt (f 0))^3≠0:=by rw [h0,Real.sqrt_one];norm_num
  have d:=hf1.neg.div H hs
  convert d using 1
  rw [h0,Real.sqrt_one]
  ring

end XuGap.ActualStationarySqrtNormalizer948
end
#print axioms XuGap.ActualStationarySqrtNormalizer948.normalizer_deriv
#print axioms XuGap.ActualStationarySqrtNormalizer948.actual_sqrt_coefficients
