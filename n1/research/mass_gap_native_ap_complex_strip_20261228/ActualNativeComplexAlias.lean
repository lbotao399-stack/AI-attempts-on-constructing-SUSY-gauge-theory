import XuGap.NativeSmoothBandAlias947
import Mathlib
namespace XuGap.ActualNativeComplexAlias
noncomputable section
open Complex
open XuGap.NativeSmoothBandAlias947

/-- Real sine magnitude lower bound on an arbitrary imaginary translate:
the real component is sin(x) cosh(y). -/
theorem sin_real_lower (z:ℂ) : |Real.sin z.re| ≤ ‖Complex.sin z‖ := by
  have h : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
    rw [Complex.sin_eq]
    simp [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.sin_ofReal_re,Complex.cosh_ofReal_re]
  calc
    |Real.sin z.re| ≤ |Real.sin z.re| * Real.cosh z.im := by
      nlinarith [Real.one_le_cosh z.im, abs_nonneg (Real.sin z.re)]
    _ = |(Complex.sin z).re| := by
      rw [h, abs_mul, abs_of_pos (Real.cosh_pos _)]
    _ ≤ ‖Complex.sin z‖ := Complex.abs_re_le_norm _

/-- No bound on real momentum is required for the complex numerator. -/
theorem sin_strip_upper (z:ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  unfold Complex.sin
  rw [norm_div,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖=2 by norm_num]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
  calc
    ‖Complex.exp (-z*Complex.I)-Complex.exp (z*Complex.I)‖ ≤
      ‖Complex.exp (-z*Complex.I)‖ + ‖Complex.exp (z*Complex.I)‖ := norm_sub_le _ _
    _ = Real.exp z.im + Real.exp (-z.im) := by simp [Complex.norm_exp, Complex.mul_re]
    _ ≤ Real.exp |z.im| * 2 := by
      have h1:=Real.exp_le_exp.mpr (le_abs_self z.im)
      have h2:=Real.exp_le_exp.mpr (neg_le_abs z.im)
      linarith

/-- Literal nonprincipal alias bound, uniformly for all M≥1 and for
all centered real alias representatives. -/
theorem alias_sine_denominator (M:ℕ) (hM:0<M) (p:ℂ) (r:ℤ)
    (hp:|p.re|≤Real.pi) (hr:r≠0)
    (hq:|((p.re+2*Real.pi*(r:ℝ))/(M:ℝ))|≤Real.pi) :
    |(r:ℝ)|≤ ‖(M:ℂ)*Complex.sin ((p+2*(Real.pi:ℂ)*(r:ℂ))/(M:ℂ)/2)‖ := by
  have hm : 0<(M:ℝ):=by exact_mod_cast hM
  let q:ℂ := (p+2*(Real.pi:ℂ)*(r:ℂ))/(M:ℂ)
  have hqre : q.re=(p.re+2*Real.pi*(r:ℝ))/(M:ℝ):=by
    unfold q
    rw [Complex.div_re]
    simp
    field_simp
    ring
  have h1 := half_sin_lower q.re (by simpa [hqre] using hq)
  have h2 := sin_real_lower (q/2)
  have hs : (q/2).re = q.re/2 := by simp [Complex.div_re]
  rw [hs] at h2
  have h3 := alias_argument_lower p.re hp r hr
  have h4 : |(r:ℝ)|≤(M:ℝ)*(|q.re|/Real.pi):=by
    rw [hqre,abs_div,abs_of_pos hm]
    have hh : |(r:ℝ)| ≤ |p.re+2*Real.pi*(r:ℝ)|/Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by simpa [mul_comm] using h3)
    convert hh using 1
    field_simp [hm.ne', Real.pi_ne_zero]
    ring
  change |(r:ℝ)|≤ ‖(M:ℂ)*Complex.sin (q/2)‖
  rw [norm_mul, Complex.norm_natCast]
  exact h4.trans (mul_le_mul_of_nonneg_left (h1.trans h2) hm.le)

/-- The sinc geometric quotient bound for every nonzero alias, with
the actual imaginary momentum strip width in its numerator. -/
theorem alias_complex_box_bound (M:ℕ) (hM:0<M) (p:ℂ) (r:ℤ)
    (hp:|p.re|≤Real.pi) (hr:r≠0)
    (hq:|((p.re+2*Real.pi*(r:ℝ))/(M:ℝ))|≤Real.pi) :
    ‖Complex.sin ((p+2*(Real.pi:ℂ)*(r:ℂ))/2) /
        ((M:ℂ)*Complex.sin ((p+2*(Real.pi:ℂ)*(r:ℂ))/(M:ℂ)/2))‖
      ≤ 2*Real.exp (|p.im|/2)/(1+|(r:ℝ)|) := by
  have hrp : 0 < |(r:ℝ)| :=abs_pos.mpr (by exact_mod_cast hr)
  have hr1 : 1 ≤ |(r:ℝ)| :=by exact_mod_cast Int.one_le_abs hr
  have hd := alias_sine_denominator M hM p r hp hr hq
  have hn := sin_strip_upper ((p+2*(Real.pi:ℂ)*(r:ℂ))/2)
  have he : ((p+2*(Real.pi:ℂ)*(r:ℂ))/2).im=p.im/2 := by
    simp [Complex.div_im,Complex.mul_im,Complex.add_im]
  rw [he,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at hn
  rw [norm_div]
  calc
    _ ≤ Real.exp (|p.im|/2)/|(r:ℝ)| :=
      (div_le_div_of_nonneg_right hn (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le hrp hd)
    _ ≤ _ := by
      apply (div_le_div_iff₀ hrp (by positivity:0 < 1 + |(r:ℝ)|)).mpr
      nlinarith [Real.exp_pos (|p.im|/2), mul_nonneg (sub_nonneg.mpr hr1) (Real.exp_pos (|p.im|/2)).le]


/-- Entire centered box polynomial on the odd-width actual native chart. -/
def complexDirichletBox (k:ℕ) (q:ℂ) : ℂ :=
  (1+2*(∑ j∈Finset.range k,Complex.cos (((j:ℂ)+1)*q)))/((2*k+1:ℕ):ℂ)

theorem complex_dirichlet_telescoping (k:ℕ) (q:ℂ) :
    Complex.sin (q/2)*(1+2*(∑ j∈Finset.range k,Complex.cos (((j:ℂ)+1)*q))) =
      Complex.sin (((2*k+1:ℕ):ℂ)*q/2) := by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ha := Complex.sin_add (((k:ℂ)+1)*q) (q/2)
    have hb := Complex.sin_sub (((k:ℂ)+1)*q) (q/2)
    have h1 : ((k:ℂ)+1)*q+q/2=((2*(k+1)+1:ℕ):ℂ)*q/2:=by push_cast; ring
    have h2 : ((k:ℂ)+1)*q-q/2=((2*k+1:ℕ):ℂ)*q/2:=by push_cast; ring
    rw [h1] at ha
    rw [h2] at hb
    have he : Complex.sin (q/2)*2*Complex.cos (((k:ℂ)+1)*q)=
        Complex.sin (((2*(k+1)+1:ℕ):ℂ)*q/2)-Complex.sin (((2*k+1:ℕ):ℂ)*q/2):=by
      calc
        _ = (Complex.sin (((k:ℂ)+1)*q)*Complex.cos (q/2)+Complex.cos (((k:ℂ)+1)*q)*Complex.sin (q/2)) -
          (Complex.sin (((k:ℂ)+1)*q)*Complex.cos (q/2)-Complex.cos (((k:ℂ)+1)*q)*Complex.sin (q/2)) := by ring
        _ = _ := by rw [←ha,←hb]
    calc
      _ = Complex.sin (q/2)*(1+2*(∑ j∈Finset.range k,Complex.cos (((j:ℂ)+1)*q)))+
          Complex.sin (q/2)*2*Complex.cos (((k:ℂ)+1)*q):=by ring
      _ = _ := by rw [ih,he]; ring

theorem complexDirichletBox_eq_quotient (k:ℕ) (q:ℂ) (h:Complex.sin (q/2)≠0) :
    complexDirichletBox k q= Complex.sin (((2*k+1:ℕ):ℂ)*q/2) /
      (((2*k+1:ℕ):ℂ)*Complex.sin (q/2)) :=by
  have hM : ((2*k+1:ℕ):ℂ)≠0:=by exact_mod_cast (show (2*k+1:ℕ)≠0 by omega)
  unfold complexDirichletBox
  apply (div_eq_div_iff hM (mul_ne_zero hM h)).mpr
  rw [←complex_dirichlet_telescoping]
  ring

theorem cos_strip_upper (z:ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  unfold Complex.cos
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
  calc
    ‖Complex.exp (z*Complex.I)+Complex.exp (-z*Complex.I)‖ ≤
      ‖Complex.exp (z*Complex.I)‖ + ‖Complex.exp (-z*Complex.I)‖ := norm_add_le _ _
    _ = Real.exp (-z.im)+Real.exp z.im := by simp [Complex.norm_exp,Complex.mul_re]
    _ ≤ Real.exp |z.im| * 2 := by
      have h1:=Real.exp_le_exp.mpr (le_abs_self z.im)
      have h2:=Real.exp_le_exp.mpr (neg_le_abs z.im)
      linarith

/-- Uniform geometric polynomial bound including the actual removable
principal alias. Bound is independent of the odd width M. -/
theorem complexDirichletBox_strip (k:ℕ) (q:ℂ) :
    ‖complexDirichletBox k q‖≤ Real.exp ((k:ℝ)*|q.im|) := by
  have hE : 1≤ Real.exp ((k:ℝ)*|q.im|):=by
    rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have hsum : ‖∑ j∈Finset.range k,Complex.cos (((j:ℂ)+1)*q)‖≤
      (k:ℝ)*Real.exp ((k:ℝ)*|q.im|):=by
    calc
      _ ≤ ∑ j∈Finset.range k,‖Complex.cos (((j:ℂ)+1)*q)‖ := norm_sum_le _ _
      _ ≤ ∑ _j∈Finset.range k,Real.exp ((k:ℝ)*|q.im|) := by
        apply Finset.sum_le_sum
        intro j hj
        apply (cos_strip_upper _).trans
        apply Real.exp_le_exp.mpr
        have h : (j:ℝ)+1≤(k:ℝ):=by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        rw [show (((j:ℂ)+1)*q).im=((j:ℝ)+1)*q.im by simp [Complex.mul_im,Complex.add_re,Complex.add_im]]
        rw [abs_mul,abs_of_nonneg (by positivity :0≤(j:ℝ)+1)]
        exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = _ := by simp
  unfold complexDirichletBox
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity:0<((2*k+1:ℕ):ℝ))).mpr
  calc
    _ ≤ ‖(1:ℂ)‖+‖(2:ℂ)*(∑ j∈Finset.range k,Complex.cos (((j:ℂ)+1)*q))‖:=norm_add_le _ _
    _ ≤ Real.exp ((k:ℝ)*|q.im|) * ((2*k+1:ℕ):ℝ) := by
      rw [norm_one,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
      push_cast
      linarith

theorem complexDirichletBox_differentiable (k:ℕ) : Differentiable ℂ (complexDirichletBox k) := by
  have h (j:ℕ) : Differentiable ℂ (fun q:ℂ=>Complex.cos (((j:ℂ)+1)*q)):=
    Complex.differentiable_cos.comp ((differentiable_const (((j:ℂ)+1))).mul differentiable_id)
  have hs (s:Finset ℕ) : Differentiable ℂ (fun q:ℂ=> ∑ j∈s,Complex.cos (((j:ℂ)+1)*q)):=by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih
  unfold complexDirichletBox
  exact ((differentiable_const (1:ℂ)).add ((differentiable_const (2:ℂ)).mul (hs (Finset.range k)))).div_const _

#print axioms XuGap.ActualNativeComplexAlias.complex_dirichlet_telescoping
#print axioms XuGap.ActualNativeComplexAlias.complexDirichletBox_eq_quotient
#print axioms XuGap.ActualNativeComplexAlias.cos_strip_upper
#print axioms XuGap.ActualNativeComplexAlias.complexDirichletBox_strip
#print axioms XuGap.ActualNativeComplexAlias.complexDirichletBox_differentiable
#print axioms XuGap.ActualNativeComplexAlias.sin_real_lower
#print axioms XuGap.ActualNativeComplexAlias.sin_strip_upper
#print axioms XuGap.ActualNativeComplexAlias.alias_sine_denominator
#print axioms XuGap.ActualNativeComplexAlias.alias_complex_box_bound
end
end XuGap.ActualNativeComplexAlias
