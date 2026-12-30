import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Explicit future-cone margin for the actual imaginary boost in the
time/first spatial direction, in the local spacelike chart. Finite real
arithmetic/geometry, not a physical analytic continuation premise. -/
namespace XuGap.ActualSpacelikeBoost851
abbrev E3 := EuclideanSpace ℝ (Fin 3)
noncomputable def axis : E3 := EuclideanSpace.single 0 1
noncomputable def perp (b : E3) : E3 := b - b 0 • axis
noncomputable def boostSpatial (c s t : ℝ) (b : E3) : E3 :=
  c • b + (1-c) • perp b + (s*t) • axis
def boostTime (c s a x : ℝ) : ℝ := c*a+s*x

theorem axis_norm : ‖axis‖ = 1 := by simp [axis]

theorem boost_first (c s t : ℝ) (b : E3) :
    boostSpatial c s t b 0 = c*b 0+s*t := by
  simp [boostSpatial,perp,axis,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
    smul_eq_mul]

theorem boost_other (c s t : ℝ) (b : E3) (i : Fin 3) (hi : i ≠ 0) :
    boostSpatial c s t b i = b i := by
  simp only [boostSpatial,perp,axis,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
    PiLp.single_apply,smul_eq_mul,if_neg hi]
  ring

theorem spatial_norm (c s t : ℝ) (b : E3) (hc : 0≤c) (hc1 : c≤1) (hs : 0≤s) :
    ‖boostSpatial c s t b‖ ≤ c*‖b‖+(1-c)*‖perp b‖+s*|t| := by
  unfold boostSpatial
  calc
    _ ≤ ‖c • b + (1-c) • perp b‖+‖(s*t) • axis‖ := norm_add_le _ _
    _ ≤ (‖c • b‖+‖(1-c) • perp b‖)+‖(s*t) • axis‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by
      rw [norm_smul,norm_smul,norm_smul,axis_norm,Real.norm_eq_abs,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg (sub_nonneg.mpr hc1),
        abs_mul,abs_of_nonneg hs,mul_one]

theorem strict_margin (c s a x t r : ℝ) (b : E3)
    (hc : 0<c) (hc1 : c≤1) (hs : 0≤s) (hcs : 1-c≤s)
    (hr : 0<r) (ha : ‖b‖<a) (hx : r/2≤x) (ht : |t|≤r/4)
    (hp : ‖perp b‖≤r/8) :
    ‖boostSpatial c s t b‖ < boostTime c s a x := by
  have hn := spatial_norm c s t b hc.le hc1 hs
  have h1 : c*‖b‖ < c*a := mul_lt_mul_of_pos_left ha hc
  have h2 : (1-c)*‖perp b‖ ≤ s*(r/8) := by
    calc
      _ ≤ s*‖perp b‖ := mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hs
  have h3 : s*|t|≤s*(r/4) := mul_le_mul_of_nonneg_left ht hs
  have h4 : s*(r/2)≤s*x := mul_le_mul_of_nonneg_left hx hs
  have h5 : 0≤s*r := mul_nonneg hs hr.le
  unfold boostTime
  linarith only [hn,h1,h2,h3,h4,h5]

theorem actual_trig_margin (θ a x t r : ℝ) (b : E3)
    (hθ : 0≤θ) (hθ1 : θ≤Real.pi/4)
    (hr : 0<r) (ha : ‖b‖<a) (hx : r/2≤x) (ht : |t|≤r/4)
    (hp : ‖perp b‖≤r/8) :
    ‖boostSpatial (Real.cos θ) (Real.sin θ) t b‖ <
      boostTime (Real.cos θ) (Real.sin θ) a x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0<Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hs : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ (by linarith)
  have hcs : 1-Real.cos θ≤Real.sin θ := by
    by_contra! h
    have hpos: 0 < (1-Real.cos θ-Real.sin θ)*(1+Real.cos θ+Real.sin θ) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg hc.le hs]
  exact strict_margin _ _ _ _ _ _ b hc (Real.cos_le_one _) hs hcs hr ha hx ht hp

noncomputable def complexBoostTime (τ zt zx : ℂ) : ℂ :=
  Complex.cosh τ*zt + Complex.sinh τ*zx
noncomputable def complexBoostFirst (τ zt zx : ℂ) : ℂ :=
  Complex.sinh τ*zt + Complex.cosh τ*zx

theorem actual_imag_time (θ : ℝ) (zt zx : ℂ) :
    (complexBoostTime ((θ:ℂ)*Complex.I) zt zx).im =
      boostTime (Real.cos θ) (Real.sin θ) zt.im zx.re := by
  simp [complexBoostTime,boostTime,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.mul_im,Complex.mul_re,Complex.add_im]

theorem actual_imag_first (θ : ℝ) (zt zx : ℂ) :
    (complexBoostFirst ((θ:ℂ)*Complex.I) zt zx).im =
      Real.cos θ*zx.im+Real.sin θ*zt.re := by
  simp [complexBoostFirst,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.mul_im,Complex.mul_re,Complex.add_im,add_comm]

end XuGap.ActualSpacelikeBoost851
#print axioms XuGap.ActualSpacelikeBoost851.boost_first
#print axioms XuGap.ActualSpacelikeBoost851.boost_other
#print axioms XuGap.ActualSpacelikeBoost851.spatial_norm
#print axioms XuGap.ActualSpacelikeBoost851.strict_margin
#print axioms XuGap.ActualSpacelikeBoost851.actual_trig_margin
#print axioms XuGap.ActualSpacelikeBoost851.actual_imag_time
#print axioms XuGap.ActualSpacelikeBoost851.actual_imag_first
