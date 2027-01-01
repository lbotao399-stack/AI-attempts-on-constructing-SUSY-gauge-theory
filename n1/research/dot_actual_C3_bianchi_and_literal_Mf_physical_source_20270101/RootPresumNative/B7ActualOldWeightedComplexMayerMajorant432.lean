import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Weighted majorization of a genuine complex Mayer
label without replacing its signed numerical factor. -/
namespace Step17Source.Occupied.Marked
noncomputable section

theorem actualOldComplexMayerNormExp432(u:ℂ):
    ‖Complex.exp u-1‖≤Real.exp ‖u‖-1:=by
  simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum u 1

theorem actualOldMayerWeightConvex432(t w:ℝ)(hw:1≤w):
    w*(Real.exp t-1)≤Real.exp (w*t)-1:=by
  have hp:0<w:=lt_of_lt_of_le zero_lt_one hw
  have ha:0≤1/w:=by positivity
  have hb:0≤1-1/w:=by rw [sub_nonneg,div_le_iff₀ hp];simpa using hw
  have h:=convexOn_exp.2 (Set.mem_univ (w*t)) (Set.mem_univ (0:ℝ))
    ha hb (by ring:1/w+(1-1/w)=1)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at h
  have he:(1/w)*(w*t)=t:=by field_simp
  rw [he] at h
  have hm:=mul_le_mul_of_nonneg_left h hp.le
  have hc:w*((1/w)*Real.exp (w*t)+(1-1/w))=Real.exp (w*t)+w-1:=by field_simp;ring
  rw [hc] at hm
  linarith

theorem actualOldWeightedComplexMayerNorm432(u:ℂ)(w:ℝ)(hw:1≤w):
    w*‖Complex.exp u-1‖≤Real.exp (w*‖u‖)-1:=
  (mul_le_mul_of_nonneg_left (actualOldComplexMayerNormExp432 u)
    ((by norm_num:0≤(1:ℝ)).trans hw)).trans (actualOldMayerWeightConvex432 ‖u‖ w hw)
end
end Step17Source.Occupied.Marked
