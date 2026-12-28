import XuGap.NativeOverlapGradientSymbol947
namespace XuGap.NativeSmoothBandAlias947
noncomputable section
open scoped BigOperators
open Real Finset XuGap.NativeOverlapGradientSymbol947

/-- Exact elementary finite geometric sine bound used at every
literal alias, including the zero removable branch. -/
theorem abs_sin_nat_mul_le (M:ℕ) (x:ℝ) : |Real.sin ((M:ℝ)*x)|≤(M:ℝ) * |Real.sin x| := by
  induction M with
  | zero=>simp
  | succ M ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    calc
      _≤ |Real.sin ((M:ℝ)*x)*Real.cos x| + |Real.cos ((M:ℝ)*x)*Real.sin x|:=abs_add_le _ _
      _≤(M:ℝ) * |Real.sin x| * 1+1 * |Real.sin x|:=by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul ih (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _))
      _=_:=by ring

theorem half_sin_lower (q:ℝ) (hq:|q|≤Real.pi) :
    |q|/Real.pi≤ |Real.sin (q/2)| := by
  have hp : |q/2|≤Real.pi/2 := by rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]; linarith
  -- use Jordan at the positive absolute half-angle and parity
  have hh:=Real.mul_le_sin (abs_nonneg (q/2)) hp
  have he : Real.sin |q/2|=|Real.sin (q/2)| := by
    by_cases hx:0≤q/2
    · rw [abs_of_nonneg hx,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [abs_le.mp hp]))]
    · have hx':q/2<0:=lt_of_not_ge hx
      rw [abs_of_neg hx',Real.sin_neg,abs_of_nonpos]
      have hh:=Real.sin_nonneg_of_nonneg_of_le_pi (x:=-(q/2)) (by linarith) (by linarith [abs_le.mp hp])
      rw [Real.sin_neg] at hh
      linarith
  rw [he,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at hh
  convert hh using 1
  ring

def boxFactor (M:ℕ) (q:ℝ) : ℝ :=
  if q=0 then 1 else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

theorem boxFactor_le_one (M:ℕ) (hM:0<M) (q:ℝ) (hq:|q|≤Real.pi) :
    |boxFactor M q|≤1 := by
  unfold boxFactor
  split
  · norm_num
  · rename_i h
    have hs : 0 < |Real.sin (q/2)| :=
      lt_of_lt_of_le (div_pos (abs_pos.mpr h) Real.pi_pos) (half_sin_lower q hq)
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤(M:ℝ))]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul,show (M:ℝ)*q/2=(M:ℝ)*(q/2) by ring]
    exact abs_sin_nat_mul_le M (q/2)

theorem alias_argument_lower (p:ℝ) (hp:|p|≤Real.pi) (r:ℤ) (hr:r≠0) :
    Real.pi * |((r:ℤ):ℝ)|≤ |p+2*Real.pi*(r:ℝ)| := by
  have h : (1:ℝ)≤ |(r:ℝ)| := by
    exact_mod_cast (Int.one_le_abs hr)
  have hh := abs_add (p+2*Real.pi*(r:ℝ)) (-p)
  rw [show p+2*Real.pi*(r:ℝ)+ -p=2*Real.pi*(r:ℝ) by ring,abs_mul,abs_mul,abs_of_nonneg Real.pi_pos.le,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_neg] at hh
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- Actual sinc box-factor alias decay on the centered cube. The
argument bound uses the genuine integer alias displacement, not an
arbitrary externally fitted envelope. -/
theorem boxFactor_alias_bound (M:ℕ) (hM:0<M) (p:ℝ) (hp:|p|≤Real.pi) (r:ℤ)
    (hq:|(p+2*Real.pi*(r:ℝ))/(M:ℝ)|≤Real.pi) :
    |boxFactor M ((p+2*Real.pi*(r:ℝ))/(M:ℝ))|≤2/(1+|(r:ℝ)|) := by
  by_cases hr:r=0
  · subst r
    simp only [Int.cast_zero,abs_zero,add_zero,div_one,mul_zero] at *
    exact (boxFactor_le_one M hM _ hq).trans (by norm_num)
  have hM' : 0<(M:ℝ):=by exact_mod_cast hM
  let q:ℝ := (p+2*Real.pi*(r:ℝ))/(M:ℝ)
  have ha : Real.pi * |(r:ℝ)|≤ |p+2*Real.pi*(r:ℝ)|:=alias_argument_lower p hp r hr
  have har:0 < |(r:ℝ)|:=abs_pos.mpr (by exact_mod_cast hr)
  have hq0 : q≠0 := by
    intro h
    have hh : |p+2*Real.pi*(r:ℝ)|=0 := by
      rw [abs_eq_zero]
      exact (div_eq_zero_iff.mp h).resolve_right hM'.ne'
    linarith [mul_pos Real.pi_pos har]
  have hb : |(r:ℝ)|≤(M:ℝ) * |Real.sin (q/2)| := by
    have h:=half_sin_lower q hq
    unfold q at h
    rw [abs_div,abs_of_pos hM'] at h
    have hh:=mul_le_mul_of_nonneg_left h hM'.le
    have hh' : |p+2*Real.pi*(r:ℝ)|/Real.pi≤(M:ℝ) * |Real.sin (q/2)| := by
      convert hh using 1
      field_simp; ring
    exact ((le_div_iff₀ Real.pi_pos).mpr (by simpa [mul_comm] using ha)).trans hh'
  have hden : 0<(M:ℝ) * |Real.sin (q/2)|:=har.trans_le hb
  have hsin : |Real.sin ((M:ℝ)*q/2)|≤1:=abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  change |boxFactor M q|≤_
  rw [boxFactor,if_neg hq0,abs_div,abs_mul,abs_of_pos hM']
  have h0 : |Real.sin ((M:ℝ)*q/2)|/((M:ℝ) * |Real.sin (q/2)|)≤1/|(r:ℝ)| :=
    (div_le_div_of_nonneg_right hsin hden.le).trans (div_le_div_of_nonneg_left zero_le_one har hb)
  apply h0.trans
  have h1 : (1:ℝ)≤ |(r:ℝ)|:=by exact_mod_cast (Int.one_le_abs hr)
  apply (div_le_div_iff₀ har (by positivity :0<1+|(r:ℝ)|)).mpr
  linarith

end
end XuGap.NativeSmoothBandAlias947
#print axioms XuGap.NativeSmoothBandAlias947.abs_sin_nat_mul_le
#print axioms XuGap.NativeSmoothBandAlias947.half_sin_lower
#print axioms XuGap.NativeSmoothBandAlias947.boxFactor_le_one
#print axioms XuGap.NativeSmoothBandAlias947.alias_argument_lower
#print axioms XuGap.NativeSmoothBandAlias947.boxFactor_alias_bound
