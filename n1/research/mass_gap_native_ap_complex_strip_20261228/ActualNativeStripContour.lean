import Mathlib
namespace XuGap.ActualNativeStripContour
noncomputable section
open scoped Interval
open Set Complex MeasureTheory intervalIntegral

/-- Exact contour shift of a periodic complex integrand on the
actual horizontal strip, including downward oriented rectangles. -/
theorem periodic_rect_shift (f:ℂ→ℂ) (L y:ℝ)
    (hper:∀ z:ℂ,f (z+(L:ℂ))=f z)
    (hc:ContinuousOn f ([[0,L]] ×ℂ [[0,y]]))
    (hd:DifferentiableOn ℂ f
      (Ioo (min 0 L) (max 0 L) ×ℂ Ioo (min 0 y) (max 0 y))) :
    (∫ x:ℝ in (0:ℝ)..L, f (x:ℂ))=(∫ x:ℝ in (0:ℝ)..L, f ((x:ℂ)+(y:ℂ)*Complex.I)) := by
  let w:ℂ:=⟨L,y⟩
  have h:=Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f (0:ℂ) w
    (by simpa [w] using hc) (by simpa [w] using hd)
  have he:(fun t:ℝ=>f ((L:ℂ)+(t:ℂ)*Complex.I))=(fun t:ℝ=>f ((t:ℂ)*Complex.I)):=by
    funext t
    rw [add_comm]
    exact hper _
  simp only [w,Complex.zero_re,Complex.zero_im,Complex.ofReal_zero,zero_mul,add_zero,zero_add] at h
  rw [he] at h
  have hh : (∫ x:ℝ in (0:ℝ)..L,f (x:ℂ))-(∫ x:ℝ in (0:ℝ)..L,f ((x:ℂ)+(y:ℂ)*Complex.I))=0:=by
    linear_combination h
  exact sub_eq_zero.mp hh

def weighted (f:ℂ→ℂ) (n:ℤ) (z:ℂ):ℂ :=f z*Complex.exp (-Complex.I*(n:ℂ)*z)

theorem weighted_periodic (f:ℂ→ℂ) (n:ℤ)
    (hper:∀ z:ℂ,f (z+(2*Real.pi:ℝ))=f z):
    ∀ z:ℂ,weighted f n (z+(2*Real.pi:ℝ))=weighted f n z:=by
  intro z
  unfold weighted
  rw [hper,mul_add,Complex.exp_add]
  have h:Complex.exp (-Complex.I*(n:ℂ)*((2*Real.pi:ℝ):ℂ))=1:=by
    rw [show -Complex.I*(n:ℂ)*((2*Real.pi:ℝ):ℂ)=((-n:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h,mul_one]

theorem weighted_norm (f:ℂ→ℂ) (n:ℤ) (x y:ℝ):
    ‖weighted f n ((x:ℂ)+(y:ℂ)*Complex.I)‖=
      ‖f ((x:ℂ)+(y:ℂ)*Complex.I)‖*Real.exp ((n:ℝ)*y):=by
  unfold weighted
  rw [norm_mul,Complex.norm_exp]
  congr 2
  simp [Complex.mul_re,Complex.mul_im]

def stripCoeff (f:ℂ→ℂ) (n:ℤ):ℂ:=
  ((2*Real.pi:ℝ)⁻¹:ℂ)*(∫ x:ℝ in (0:ℝ)..(2*Real.pi),weighted f n (x:ℂ))

/-- Actual exponential contour estimate for a scalar Fourier
coefficient. Holomorphic extension and its uniform norm are
explicit analytic symbol hypotheses. -/
theorem stripCoeff_bound (f:ℂ→ℂ) (n:ℤ) (c A:ℝ)
    (hc:0<c)
    (hper:∀ z:ℂ,f (z+(2*Real.pi:ℝ))=f z)
    (hcont:ContinuousOn f {z:ℂ| |z.im|≤c})
    (hdiff:DifferentiableOn ℂ f {z:ℂ| |z.im|<c})
    (hbound:∀ z:ℂ,|z.im|≤c→‖f z‖≤A):
    ‖stripCoeff f n‖≤ A*Real.exp (-c*|(n:ℝ)|):=by
  let y:ℝ:=if 0≤n then -c else c
  have hy:|y|=c:=by unfold y; split <;> simp [hc.le]
  have hny:(n:ℝ)*y= -c*|(n:ℝ)|:=by
    unfold y
    split
    next h=>rw [abs_of_nonneg (by exact_mod_cast h : 0≤(n:ℝ))]; ring
    next h=>rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge h) : (n:ℝ)<0)]; ring
  have hcR:ContinuousOn (weighted f n) ([[0,2*Real.pi]] ×ℂ [[0,y]]):=by
    apply (hcont.mono _).mul
    · exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · intro z hz
      rw [mem_reProdIm] at hz
      change |z.im|≤c
      have hz':z.im∈Icc (min 0 y) (max 0 y):=hz.2
      rw [abs_le]
      constructor
      · exact (le_min (by linarith) ((abs_le.mp (le_of_eq hy)).1)).trans hz'.1
      · exact hz'.2.trans (max_le (by linarith) ((abs_le.mp (le_of_eq hy)).2))
  have hdR:DifferentiableOn ℂ (weighted f n)
      (Ioo (min 0 (2*Real.pi)) (max 0 (2*Real.pi)) ×ℂ Ioo (min 0 y) (max 0 y)):=by
    apply (hdiff.mono _).mul
    · exact (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).differentiableOn
    · intro z hz
      rw [mem_reProdIm] at hz
      change |z.im|<c
      rw [abs_lt]
      constructor
      · exact (le_min (by linarith) ((abs_le.mp (le_of_eq hy)).1)).trans_lt hz.2.1
      · exact hz.2.2.trans_le (max_le (by linarith) ((abs_le.mp (le_of_eq hy)).2))
  have hshift:=periodic_rect_shift (weighted f n) (2*Real.pi) y (weighted_periodic f n hper) hcR hdR
  unfold stripCoeff
  rw [hshift,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi)]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*Real.pi) (C:=A*Real.exp (-c*|(n:ℝ)|))
    (f:=fun x:ℝ=>weighted f n ((x:ℂ)+(y:ℂ)*Complex.I)) (fun x _=>by
      rw [weighted_norm,hny]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply hbound
      simp [Complex.add_im,Complex.mul_im,hy])
  have he:|2*Real.pi-0|=2*Real.pi:=by simp [abs_of_pos (show 0<2*Real.pi by positivity)]
  rw [he] at hi
  calc
    _≤ (2*Real.pi)⁻¹*((2*Real.pi)*(A*Real.exp (-c*|(n:ℝ)|))):=
      mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hi) (by positivity)
    _=_:=by rw [←mul_assoc,inv_mul_cancel₀ (by positivity : 2*Real.pi≠0),one_mul]

#print axioms XuGap.ActualNativeStripContour.periodic_rect_shift
#print axioms XuGap.ActualNativeStripContour.weighted_periodic
#print axioms XuGap.ActualNativeStripContour.weighted_norm
#print axioms XuGap.ActualNativeStripContour.stripCoeff_bound
end
end XuGap.ActualNativeStripContour
