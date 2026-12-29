import XuGap.OriginalShortGaussianProfileProduct851
import XuGap.OriginalShortCommonBoxMask851
namespace XuGap.NativeSchwartz
noncomputable section
/-- On the actual good common box a relative scalar log with size at
most one changes a weight linearly, not by a volume-dependent factor. -/
theorem originalShortExpRelative851 (x:ℝ)(hx:|x|≤1):
    |Real.exp x-1|≤Real.exp 1*|x|:=by
  by_cases hp:0≤x
  · have hx1:x≤1:=(le_abs_self x).trans hx
    have hE:1≤Real.exp x:=by simpa using Real.exp_le_exp.mpr hp
    have h0:1-x≤Real.exp (-x):=by simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-x)
    have hh:Real.exp x*Real.exp (-x)=1:=by rw [←Real.exp_add];simp
    have hlin:Real.exp x-1≤Real.exp x*x:=by
      have hm:=mul_le_mul_of_nonneg_left h0 (Real.exp_nonneg x)
      rw [hh] at hm
      linarith only [hm]
    rw [abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hE)]
    exact hlin.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx1) hp)
  · have hn:x≤0:=le_of_not_ge hp
    have hE:Real.exp x≤1:=by simpa using Real.exp_le_exp.mpr hn
    have hlin:1-Real.exp x≤-x:=by linarith [Real.add_one_le_exp x]
    rw [abs_of_nonpos hn,abs_of_nonpos (sub_nonpos.mpr hE)]
    have h1:1≤Real.exp 1:=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by norm_num)
    simpa only [neg_sub] using hlin.trans (by simpa using mul_le_mul_of_nonneg_right h1 (neg_nonneg.mpr hn))
/-- The original profile is retained. Its deficit and the relative
log are separate, both on the same literal coordinate. No mass or
normalization independent of this scalar is introduced. -/
theorem originalShortRelativeProfile851 (χ x:ℝ)(hχ:0≤χ)(hχ1:χ≤1)
    (hx:χ≠0→|x|≤1):
    |χ*Real.exp x-1|≤(1-χ)+Real.exp 1*(χ*|x|):=by
  by_cases hzero:χ=0
  · simp [hzero]
  have ht:=originalShortExpRelative851 x (hx hzero)
  rw [show χ*Real.exp x-1=χ*(Real.exp x-1)-(1-χ) by ring]
  calc
    _≤|χ*(Real.exp x-1)|+|1-χ|:=abs_sub _ _
    _=χ*|Real.exp x-1|+(1-χ):=by rw [abs_mul,abs_of_nonneg hχ,abs_of_nonneg (sub_nonneg.mpr hχ1)]
    _≤_:=by
      have hh:=mul_le_mul_of_nonneg_left ht hχ
      linarith only [hh]
#print axioms originalShortExpRelative851
#print axioms originalShortRelativeProfile851
end
end XuGap.NativeSchwartz
