import XuGap.ActualU03RadiusBudget948

/-! Actual fixed adjacent geometric reserve by a purely algebraic
power/log gap estimate. The reference delay may be enlarged; there is
no need for a calculus typeclass identification. -/
noncomputable section
namespace Paper.Step13RadiusGrowth
open XuGap.ActualU03RadiusBudget948

theorem power_gap (a b:ℝ) (ha:0≤a) (hab:a≤b) :
    ∀ n:ℕ,b^(n+1)-a^(n+1)≤((n:ℝ)+1)*(b-a)*b^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hb:0≤b:=ha.trans hab
    have hm:=mul_le_mul_of_nonneg_left ih hb
    have hpow:=pow_le_pow_left₀ ha hab (n+1)
    have hp:=mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hab)
    calc
      _ = b*(b^(n+1)-a^(n+1))+(b-a)*a^(n+1) := by
        rw [show n.succ+1=(n+1)+1 by omega,pow_succ b,pow_succ a]
        ring
      _ ≤ b*(((n:ℝ)+1)*(b-a)*b^n)+(b-a)*b^(n+1) := add_le_add hm hp
      _ = _ := by push_cast; rw [pow_succ b]; ring

/-- Actual adjacent fixed-reference x,y with y>x. The original large
delay trivially supplies Z(y)≤2 Z(x) and the explicit large Z floor. -/
theorem radius_growth_adjacent (x y:ℝ) (hx:0<x) (hxy:x≤y)
    (hZ:60*(2:ℝ)^29≤Z x) (hclose:Z y≤2*Z x) :
    (y-x)/(2*(Z y)^30)≤radius y-radius x := by
  let a:=Z x
  let b:=Z y
  have ha : 0<a := by dsimp [a]; exact (by positivity : (0:ℝ)<60*2^29).trans_le hZ
  have hy:0<y:=hx.trans_le hxy
  have hab:a≤b:=by dsimp [a,b,Z]; gcongr
  have hb:0<b:=ha.trans_le hab
  have hg : b-a≤(y-x)/x := by
    dsimp [a,b,Z]
    have h:=Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    rw [sub_div,div_self hx.ne']
    linarith
  have hpow:=power_gap a b ha.le hab 29
  norm_num at hpow
  have hp : b^29≤(2:ℝ)^29*a^29 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ hb.le hclose _
  have hzpow : 30*b^29≤a^30/2 := by
    have h1:=mul_le_mul_of_nonneg_right hZ (pow_nonneg ha.le 29)
    have h2:=mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤60 by norm_num)
    change 60*(2:ℝ)^29*a^29≤a*a^29 at h1
    rw [show a*a^29=a^30 by ring] at h1
    linarith only [h1,h2]
  have hlogmul : x*(b-a)≤y-x := by
    have hh:=(le_div_iff₀ hx).mp hg
    simpa [mul_comm] using hh
  have h1:=mul_le_mul_of_nonneg_left hpow hx.le
  have h2:=mul_le_mul_of_nonneg_right hlogmul (by positivity : 0≤30*b^29)
  have h3:=mul_le_mul_of_nonneg_left hzpow (sub_nonneg.mpr hxy)
  have hgap : x*(b^30-a^30)≤(y-x)*(a^30/2) := by
    calc
      _≤x*(30*(b-a)*b^29):=by linarith only [h1]
      _=(x*(b-a))*(30*b^29):=by ring
      _≤(y-x)*(30*b^29):=h2
      _≤_:=h3
  change (y-x)/(2*b^30)≤y/b^30-x/a^30
  apply (mul_le_mul_iff_right₀ (show 0<2*a^30*b^30 by positivity)).mp
  calc
    _=(y-x)*a^30:=by field_simp [ha.ne',hb.ne']
    _≤2*(y*a^30-x*b^30):=by linarith only [hgap]
    _=_:=by field_simp [ha.ne',hb.ne']

end Paper.Step13RadiusGrowth
#print axioms Paper.Step13RadiusGrowth.power_gap
#print axioms Paper.Step13RadiusGrowth.radius_growth_adjacent
