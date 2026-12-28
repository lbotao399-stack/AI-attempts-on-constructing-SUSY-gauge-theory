import Mathlib
namespace XuGap.MagneticLandauWeakKernel947
noncomputable section
open MeasureTheory Set

/-- Every continuous compactly supported scalar test of zero integral
has a compact C¹ primitive. The support is obtained from the actual
indefinite interval integral, not assumed as a distribution axiom. -/
theorem compact_zero_mean_primitive (g : ℝ→ℝ) (hc : Continuous g)
    (hs : HasCompactSupport g) (hz : ∫ x, g x = 0) :
    ∃ G : ℝ→ℝ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ ∀ x, deriv G x = g x := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0:ℝ)).mp hs.isBounded
  let R := max r 0+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsub : Function.support g ⊆ Ioo (-R) R := by
    intro x hx
    have hh := hr (subset_tsupport g hx)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hh
    have hhh : |x| < R := lt_trans hh (by dsimp [R]; linarith [le_max_left r 0])
    exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
  let G : ℝ→ℝ := fun x => ∫ t in (-R)..x, g t
  have hd (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hder : deriv G = g := funext (fun x => (hd x).deriv)
  refine ⟨G,?_,?_,fun x => congrFun hder x⟩
  · exact (contDiff_one_iff_deriv).2 ⟨fun x => (hd x).differentiableAt, by rw [hder]; exact hc⟩
  · apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Icc (-R) R)
    rw [Function.support_subset_iff']
    intro x hx
    by_cases hxr : x < -R
    · have he : EqOn g (fun _ => (0:ℝ)) (uIcc (-R) x) := by
        intro t ht
        by_contra hne
        have hmem : t∈Function.support g := hne
        have hlt := (hsub hmem).1
        rw [uIcc_of_ge hxr.le] at ht
        linarith [ht.2]
      dsimp [G]
      rw [intervalIntegral.integral_congr he]
      simp
    · have hxR : R < x := by
        by_contra hn
        exact hx ⟨le_of_not_gt hxr,le_of_not_gt hn⟩
      have he : Function.support g ⊆ Ioc (-R) x := by
        intro t ht
        exact ⟨(hsub ht).1,le_trans (hsub ht).2.le hxR.le⟩
      dsimp [G]
      rw [intervalIntegral.integral_eq_integral_of_support_subset he,hz]

/-- Distributional derivative zero implies an a.e. constant for locally
integrable complex functions on the real line. The proof reduces every
smooth compact test to a zero-mean test and uses the compact primitive. -/
theorem weak_derivative_zero_const (f : ℝ→ℂ)
    (hf : LocallyIntegrable f volume)
    (hw : ∀ φ : ℝ→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, deriv φ x • f x = 0) :
    ∃ c:ℂ, ∀ᵐ x ∂volume, f x=c := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let χ : ℝ→ℝ := b.normed volume
  have hχ : Continuous χ := (b.contDiff_normed (n:=1)).continuous
  have hsχ : HasCompactSupport χ := b.hasCompactSupport_normed
  have hiχ : ∫ x, χ x = 1 := b.integral_normed
  have hχf := hf.integrable_smul_left_of_hasCompactSupport hχ hsχ
  let c : ℂ := ∫ x, χ x • f x
  refine ⟨c,?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq hf (locallyIntegrable_const c)
  intro g hg hs
  let I := ∫ x, g x
  let t : ℝ→ℝ := fun x => g x-I*χ x
  have ht : Continuous t := hg.continuous.sub (continuous_const.mul hχ)
  have hst : HasCompactSupport t := by
    apply HasCompactSupport.of_support_subset_isCompact (hs.union hsχ)
    rw [Function.support_subset_iff']
    intro x hx
    have hg0 : g x = 0 := by
      by_contra hn
      exact hx (Or.inl (subset_tsupport g hn))
    have hχ0 : χ x = 0 := by
      by_contra hn
      exact hx (Or.inr (subset_tsupport χ hn))
    simp [t,hg0,hχ0]
  have hi : ∫ x, t x = 0 := by
    unfold t
    rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport hs)
      ((hχ.integrable_of_hasCompactSupport hsχ).const_mul I),integral_const_mul,hiχ]
    simp [I]
  obtain ⟨G,hG,hsG,hdG⟩ := compact_zero_mean_primitive t ht hst hi
  have hz := hw G hG hsG
  simp_rw [hdG] at hz
  have hgf := hf.integrable_smul_left_of_hasCompactSupport hg.continuous hs
  have hz' : (∫ x, g x • f x) - I • c=0 := by
    unfold t at hz
    simp_rw [sub_smul,mul_smul] at hz
    have hi' : Integrable (fun x => I • χ x • f x) volume := hχf.smul I
    rw [integral_sub hgf hi',integral_smul] at hz
    exact hz
  rw [integral_smul_const]
  exact sub_eq_zero.mp hz'


set_option maxHeartbeats 1000000 in
/-- A locally integrable distributional null vector of d/dx+a*x is an
actual Gaussian a.e.; no smoothness or unique-continuation assumption. -/
theorem oscillator_weak_kernel (a : ℝ) (f : ℝ→ℂ)
    (hf : LocallyIntegrable f volume)
    (hw : ∀ φ : ℝ→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, (deriv φ x-a*x*φ x) • f x = 0) :
    ∃ c:ℂ, ∀ᵐ x ∂volume, f x = Real.exp (-a*x^2/2) • c := by
  let w : ℝ→ℝ := fun x => Real.exp (a*x^2/2)
  let F : ℝ→ℂ := fun x => w x • f x
  have hwc : ContDiff ℝ 1 w := by
    unfold w
    exact Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2)
  have hwd (x : ℝ) : HasDerivAt w (a*x*w x) x := by
    have h := ((((hasDerivAt_id x).pow 2).const_mul a).div_const 2).exp
    convert h using 1
    dsimp [w]
    ring_nf
  have hFl : LocallyIntegrable F volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hc : Continuous (fun x => (w x:ℂ)) :=
      Complex.continuous_ofReal.comp hwc.continuous
    change IntegrableOn (fun x => (w x:ℂ)*f x) K volume
    exact IntegrableOn.continuousOn_mul hc.continuousOn (hf.integrableOn_isCompact hK) hK
  have hFzero : ∀ φ : ℝ→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, deriv φ x • F x=0 := by
    intro φ hφ hsφ
    let ψ : ℝ→ℝ := fun x => w x*φ x
    have hψ : ContDiff ℝ 1 ψ := hwc.mul hφ
    have hsψ : HasCompactSupport ψ := hsφ.mul_left (f:=w)
    have he (x : ℝ) : deriv ψ x-a*x*ψ x=deriv φ x*w x := by
      have h := ((hwd x).mul ((hφ.differentiable (by norm_num) x).hasDerivAt)).deriv
      change deriv ψ x = _ at h
      rw [h]
      dsimp [ψ]
      ring
    have hz := hw ψ hψ hsψ
    simp_rw [he,mul_smul] at hz
    exact hz
  obtain ⟨c,hc⟩ := weak_derivative_zero_const F hFl hFzero
  refine ⟨c,?_⟩
  filter_upwards [hc] with x hx
  have h := congrArg (fun z:ℂ => (Real.exp (-a*x^2/2)) • z) hx
  change Real.exp (-a*x^2/2) • (Real.exp (a*x^2/2) • f x) = _ at h
  rw [smul_smul,←Real.exp_add] at h
  have hz : -a*x^2/2+a*x^2/2=0 := by ring
  rw [hz,Real.exp_zero,one_smul] at h
  exact h


/-- The maximal distributional adjoint kernel is trivial in L². In
contrast with the earlier smooth statement, only the exact weak test
equation and squared integrability are required. -/
theorem oscillator_weak_adjoint_zero (a : ℝ) (ha : 0 < a) (f : ℝ→ℂ)
    (hf : LocallyIntegrable f volume) (hL2 : Integrable (fun x => ‖f x‖^2))
    (hw : ∀ φ : ℝ→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, (deriv φ x+a*x*φ x) • f x = 0) :
    ∀ᵐ x ∂volume, f x=0 := by
  have hw' : ∀ φ : ℝ→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, (deriv φ x-(-a)*x*φ x) • f x = 0 := by
    intro φ hd hs
    simpa only [neg_mul,sub_neg_eq_add] using hw φ hd hs
  obtain ⟨c,hc⟩ := oscillator_weak_kernel (-a) f hf hw'
  by_cases h : c=0
  · filter_upwards [hc] with x hx
    simp [hx,h]
  · have hn : ‖c‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
    have hEq : (fun x : ℝ => ‖f x‖^2) =ᵐ[volume]
        (fun x : ℝ => Real.exp (a*x^2)*‖c‖^2) := by
      filter_upwards [hc] with x hx
      rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,pow_two,←Real.exp_add]
      congr 2
      ring
    have hI := (hL2.congr hEq).mul_const (‖c‖^2)⁻¹
    have hbad : Integrable (fun x:ℝ => Real.exp (-(-a)*x^2)) := by
      convert hI using 1
      funext x
      rw [neg_neg,mul_assoc,mul_inv_cancel₀ hn,mul_one]
    have hh := integrable_exp_neg_mul_sq_iff.mp hbad
    linarith

end
end XuGap.MagneticLandauWeakKernel947
#print axioms XuGap.MagneticLandauWeakKernel947.compact_zero_mean_primitive
#print axioms XuGap.MagneticLandauWeakKernel947.weak_derivative_zero_const

#print axioms XuGap.MagneticLandauWeakKernel947.oscillator_weak_kernel

#print axioms XuGap.MagneticLandauWeakKernel947.oscillator_weak_adjoint_zero
