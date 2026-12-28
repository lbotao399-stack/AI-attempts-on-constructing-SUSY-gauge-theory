import Mathlib
namespace XuGap.ActualNativeOrthantScalar
noncomputable section
open scoped BigOperators
open Real

/-- Actual fixed transverse alias denominator of Wilson Ω+W. -/
def sliceDen (t b q:ℝ):ℝ:=
  Real.sqrt (1+t^2-b+2*t*(1-Real.cos q))+t-Real.cos q

theorem sliceDen_pos (t b q:ℝ) (ht:0≤t) (hb:b≤t^2) (hq:0<q) (hqπ:q≤Real.pi):
    0<sliceDen t b q:=by
  have hcos:Real.cos q<1:=by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by norm_num) hqπ hq
  have hS:1≤1+t^2-b+2*t*(1-Real.cos q):=by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr (Real.cos_le_one q))]
  have hs:1≤Real.sqrt (1+t^2-b+2*t*(1-Real.cos q)):=by
    simpa using Real.sqrt_le_sqrt hS
  unfold sliceDen
  linarith

theorem sliceDen_mono (t b x y:ℝ) (ht:0≤t) (hx:0≤x) (hy:y≤Real.pi) (hxy:x≤y):
    sliceDen t b x≤sliceDen t b y:=by
  have hc:=Real.cos_le_cos_of_nonneg_of_le_pi hx hy hxy
  have hs:Real.sqrt (1+t^2-b+2*t*(1-Real.cos x))≤
      Real.sqrt (1+t^2-b+2*t*(1-Real.cos y)):=by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hc)]
  unfold sliceDen
  linarith

/-- This is the monotone positive half-axis contribution after extracting
the equal paired sine-box numerator. Valid for each original j≥1. -/
def halfAxis (t b:ℝ) (j:ℕ) (q:ℝ):ℝ:=
  (2*Real.cos (q/2))/(Real.sin (q/2)^(2*j-1)*sliceDen t b q)

theorem halfAxis_nonneg (t b q:ℝ) (j:ℕ) (ht:0≤t) (hb:b≤t^2)
    (hq:0<q) (hqπ:q≤Real.pi):0≤halfAxis t b j q:=by
  unfold halfAxis
  have hc:0≤Real.cos (q/2):=Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have hs:0<Real.sin (q/2):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  exact div_nonneg (by positivity) (mul_nonneg (pow_nonneg hs.le _) (sliceDen_pos t b q ht hb hq hqπ).le)

theorem halfAxis_antitone (t b x y:ℝ) (j:ℕ) (ht:0≤t) (hb:b≤t^2)
    (hx:0<x) (hy:y≤Real.pi) (hxy:x≤y):
    halfAxis t b j y≤halfAxis t b j x:=by
  have hy0:0<y:=hx.trans_le hxy
  have hxπ:x≤Real.pi:=hxy.trans hy
  have hsx:0<Real.sin (x/2):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsy:0<Real.sin (y/2):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs:=Real.sin_le_sin_of_le_of_le_pi_div_two (x:=x/2) (y:=y/2)
    (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hc:=Real.cos_le_cos_of_nonneg_of_le_pi (x:=x/2) (y:=y/2)
    (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hcy:0≤Real.cos (y/2):=Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have hd:=sliceDen_mono t b x y ht hx.le hy hxy
  have hdx:=sliceDen_pos t b x ht hb hx hxπ
  have hdy:=sliceDen_pos t b y ht hb hy0 hy
  have hden:Real.sin (x/2)^(2*j-1)*sliceDen t b x≤Real.sin (y/2)^(2*j-1)*sliceDen t b y:=
    mul_le_mul (pow_le_pow_left₀ hsx.le hs _) hd hdx.le (pow_nonneg hsy.le _)
  unfold halfAxis
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- The two real graph vectors' literal stereographic involution coefficients
cannot meet antipodally when their graph vectors share an orthant. -/
theorem stereographic_inner_lower (a b d:ℝ) (ha:0≤a) (hb:0≤b) (hd:0≤d):
    2/((1+a)*(1+b))≤1+((1-a)*(1-b)+4*d)/((1+a)*(1+b)):=by
  have hp:0<(1+a)*(1+b):=by positivity
  have he:1+((1-a)*(1-b)+4*d)/((1+a)*(1+b))=
      (((1+a)*(1+b))+((1-a)*(1-b)+4*d))/((1+a)*(1+b)):=by
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg ha hb]) hp.le

#print axioms XuGap.ActualNativeOrthantScalar.sliceDen_pos
#print axioms XuGap.ActualNativeOrthantScalar.sliceDen_mono
#print axioms XuGap.ActualNativeOrthantScalar.halfAxis_nonneg
#print axioms XuGap.ActualNativeOrthantScalar.halfAxis_antitone
#print axioms XuGap.ActualNativeOrthantScalar.stereographic_inner_lower
end
end XuGap.ActualNativeOrthantScalar
