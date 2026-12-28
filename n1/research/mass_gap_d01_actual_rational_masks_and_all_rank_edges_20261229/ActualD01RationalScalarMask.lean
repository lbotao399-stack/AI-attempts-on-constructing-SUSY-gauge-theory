import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace XuGap.ActualD01RationalScalarMask
noncomputable section
open Filter
open scoped Topology
/-- m+1 is the positive integer power; t>0 is the squared physical cutoff. -/
def rationalRatio (lam t:ℝ) (m:ℕ):ℝ:=lam^(m+1)/(lam^(m+1)+t^(m+1))
theorem ratio_small (lam t:ℝ) (hlam:0≤lam) (ht:0<t) (m:ℕ):
    rationalRatio lam t m=(lam/t)^(m+1)/((lam/t)^(m+1)+1) := by
  unfold rationalRatio
  rw [div_pow]
  have htp:0<t^(m+1):=pow_pos ht _
  have hden:0<lam^(m+1)+t^(m+1):=add_pos_of_nonneg_of_pos (pow_nonneg hlam _) htp
  have hd:0<lam^(m+1)/t^(m+1)+1:=add_pos_of_nonneg_of_pos (div_nonneg (pow_nonneg hlam _) htp.le) zero_lt_one
  field_simp [htp.ne',hden.ne',hd.ne']
theorem ratio_large (lam t:ℝ) (hlam:0<lam) (ht:0≤t) (m:ℕ):
    rationalRatio lam t m=1/(1+(t/lam)^(m+1)) := by
  unfold rationalRatio
  rw [div_pow]
  have hp:0<lam^(m+1):=pow_pos hlam _
  have hden:0<lam^(m+1)+t^(m+1):=add_pos_of_pos_of_nonneg hp (pow_nonneg ht _)
  have hd:0<1+t^(m+1)/lam^(m+1):=add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (pow_nonneg ht _) hp.le)
  field_simp [hp.ne',hden.ne',hd.ne']
theorem rational_ratio_limit (lam t:ℝ) (hlam:0≤lam) (ht:0<t):
    Tendsto (rationalRatio lam t) atTop (nhds (if lam<t then 0 else if lam=t then 1/2 else 1)) := by
  rcases lt_trichotomy lam t with hlt|heq|hgt
  · rw [if_pos hlt]
    have hpow:Tendsto (fun m:ℕ=>(lam/t)^(m+1)) atTop (nhds 0):=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hlam ht.le) ((div_lt_one ht).mpr hlt)).comp (tendsto_add_atTop_nat 1)
    have he:Tendsto (fun m:ℕ=>(lam/t)^(m+1)/((lam/t)^(m+1)+1)) atTop (nhds (0/(0+1))) :=
      hpow.div (hpow.add tendsto_const_nhds) (by norm_num)
    simp only [zero_div] at he
    convert he using 1
    funext m
    exact ratio_small lam t hlam ht m
  · subst lam
    simp only [lt_self_iff_false,if_false,if_pos rfl]
    have he:rationalRatio t t=fun _=>1/2:=by
      funext m
      unfold rationalRatio
      have hp:0<t^(m+1):=pow_pos ht _
      field_simp [hp.ne',show t^(m+1)+t^(m+1)≠0 by linarith]
      ring
    rw [he]
    exact tendsto_const_nhds
  · have hn:¬lam<t:=not_lt_of_ge hgt.le
    have hne:lam≠t:=ne_of_gt hgt
    simp only [hn,hne,if_false]
    have hp:0<lam:=ht.trans hgt
    have hpow:Tendsto (fun m:ℕ=>(t/lam)^(m+1)) atTop (nhds 0):=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ht.le hp.le) ((div_lt_one hp).mpr hgt)).comp (tendsto_add_atTop_nat 1)
    have he:Tendsto (fun m:ℕ=>1/(1+(t/lam)^(m+1))) atTop (nhds (1/(1+0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hpow) (by norm_num)
    simp only [add_zero,div_one] at he
    convert he using 1
    funext m
    exact ratio_large lam t hp ht.le m
theorem rational_strict_high_limit (lam t:ℝ) (hlam:0≤lam) (ht:0<t):
    Tendsto (fun m=>2*(rationalRatio lam t m)^2-rationalRatio lam t m) atTop (nhds (if t<lam then 1 else 0)) := by
  have h:=rational_ratio_limit lam t hlam ht
  have hv:=( (h.pow 2).const_mul (2:ℝ)).sub h
  rcases lt_trichotomy lam t with hlt|heq|hgt
  · simpa [hlt,not_lt_of_ge hlt.le] using hv
  · subst lam
    norm_num at hv ⊢
    exact hv
  · norm_num [hgt,not_lt_of_ge hgt.le,ne_of_gt hgt] at hv ⊢
    exact hv
theorem rational_equal_height_limit (lam t:ℝ) (hlam:0≤lam) (ht:0<t):
    Tendsto (fun m=>4*rationalRatio lam t m*(1-rationalRatio lam t m)) atTop (nhds (if lam=t then 1 else 0)) := by
  have h:=rational_ratio_limit lam t hlam ht
  have hconst:Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (nhds 1):=tendsto_const_nhds
  have hv:=(h.const_mul (4:ℝ)).mul (hconst.sub h)
  rcases lt_trichotomy lam t with hlt|heq|hgt
  · simpa [hlt,ne_of_lt hlt] using hv
  · subst lam
    norm_num at hv ⊢
    exact hv
  · norm_num [not_lt_of_ge hgt.le,ne_of_gt hgt] at hv ⊢
    exact hv
#print axioms ratio_small
#print axioms ratio_large
#print axioms rational_ratio_limit
#print axioms rational_strict_high_limit
#print axioms rational_equal_height_limit
end
end XuGap.ActualD01RationalScalarMask
