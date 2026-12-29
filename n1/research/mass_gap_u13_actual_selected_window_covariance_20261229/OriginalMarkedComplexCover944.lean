import XuGap.OriginalMarkedComplexGaussian944

/-! The original (3) modulus multiplier is paid per actual cover,
not per unbounded ambient coordinate count. Count d≤C(1+b)^4 m
with b≤(log y)^2+1, t=1+log y≥1, gives explicit local reserve
729C/t^52. No new volume-dependent rate. -/
namespace XuGap
set_option maxHeartbeats 800000

theorem originalComplexCoverReserve944 {t b C m d:ℝ}
    (ht:1≤t) (hb:0≤b) (hC:0≤C) (hm:0≤m)
    (hbt:b≤(t-1)^2+1) (hd:d≤C*(1+b)^4*m) :
    9*d/t^60≤(729*C/t^52)*m := by
  have hbt':1+b≤3*t^2:=by nlinarith
  have hb4:(1+b)^4≤(3*t^2)^4:=pow_le_pow_left₀ (by linarith) hbt' _
  have htop:d≤C*(3*t^2)^4*m:=hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb4 hC) hm)
  have hp:0<t^60:=by positivity
  calc
    _≤9*(C*(3*t^2)^4*m)/t^60:=div_le_div_of_nonneg_right (by linarith) hp.le
    _=_:=by field_simp [show t≠0 by linarith]; ring

theorem originalComplexCoverPaid944 (β:ℂ) (hβ:0<β.re)
    {t b C m d:ℝ} (ht:1≤t) (hb:0≤b) (hC:0≤C) (hm:0≤m) (hd0:0≤d)
    (hbt:b≤(t-1)^2+1) (hd:d≤C*(1+b)^4*m)
    (hstrip:|β.im|/β.re≤6/t^30) :
    (‖β‖/β.re)^(d/2)≤Real.exp ((729*C/t^52)*m) :=
  (originalComplexCoverFactor944 β hβ hd0 hstrip).trans
    (Real.exp_le_exp.mpr (originalComplexCoverReserve944 ht hb hC hm hbt hd))

#print axioms originalComplexCoverReserve944
#print axioms originalComplexCoverPaid944
end XuGap
