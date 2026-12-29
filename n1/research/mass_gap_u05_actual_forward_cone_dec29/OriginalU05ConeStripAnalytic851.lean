import XuGap.OriginalU05ConeStripScalar851
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Filter MeasureTheory Set Complex Metric
namespace XuGap.NativeSchwartz
variable {A : Type*} [MeasurableSpace A]

/-- The literal cross spectral measure is expressed through its total
variation and integrable complex density w. Only one factor's cone support
is needed, expressed here by |p|≤E a.e.; no global cone assumption. -/
theorem originalU05ConeStripAnalytic851
    (μ : Measure A) (E p : A → ℝ) (w : A → ℂ)
    (hE : Measurable E) (hp : Measurable p) (hw : Integrable w μ)
    (hc : ∀ᵐ a ∂μ, |p a| ≤ E a)
    (s : ℝ) (hs : 0 < s) :
    AnalyticOnNhd ℝ (fun (u : ℝ) => ∫ a,
      w a * originalU05ConeStripKernel851 s (E a) (p a) (u:ℂ) ∂μ) univ := by
  let G := fun (z : ℂ) => ∫ a, w a * originalU05ConeStripKernel851 s (E a) (p a) z ∂μ
  intro x _
  let x₀ : ℂ := x
  have hn : IsOpen (ball x₀ (s/4)) := isOpen_ball
  have hdiff : DifferentiableOn ℂ G (ball x₀ (s/4)) := by
    intro z hz
    have hzim : |z.im| < s/4 := calc
      |z.im| = |(z-x₀).im| := by simp [x₀]
      _ ≤ ‖z-x₀‖ := Complex.abs_im_le_norm _
      _ < s/4 := by simpa only [mem_ball, dist_eq_norm] using hz
    let F := fun (v : ℂ) (a : A) => w a * originalU05ConeStripKernel851 s (E a) (p a) v
    let F' := fun (v : ℂ) (a : A) => w a * ((-I * (p a:ℂ)) *
      originalU05ConeStripKernel851 s (E a) (p a) v)
    have hm (v : ℂ) : AEStronglyMeasurable (F v) μ := by
      apply hw.aestronglyMeasurable.mul
      apply Measurable.aestronglyMeasurable
      unfold originalU05ConeStripKernel851
      fun_prop
    have hm' : AEStronglyMeasurable (F' z) μ := by
      apply hw.aestronglyMeasurable.mul
      apply Measurable.aestronglyMeasurable
      unfold originalU05ConeStripKernel851
      fun_prop
    have hbound (v : ℂ) (hv : v ∈ ball z (s/4)) : |v.im| ≤ s/2 := calc
      |v.im| = |(v-z).im+z.im| := by rw [sub_im,sub_add_cancel]
      _ ≤ |(v-z).im|+|z.im| := abs_add_le _ _
      _ ≤ ‖v-z‖+|z.im| := add_le_add_right (Complex.abs_im_le_norm _) _
      _ ≤ s/2 := by
        have h := hv
        rw [mem_ball,dist_eq_norm] at h
        linarith
    have hi : Integrable (F z) μ := by
      apply Integrable.mono' hw.norm (hm z)
      filter_upwards [hc] with a ha
      change ‖w a * originalU05ConeStripKernel851 s (E a) (p a) z‖ ≤ ‖w a‖
      rw [norm_mul]
      have hb := originalU05ConeStripKernel_norm851 s (E a) (p a) z hs ha (by linarith)
      have hnE := (abs_nonneg _).trans ha
      have hb1 : ‖originalU05ConeStripKernel851 s (E a) (p a) z‖ ≤ 1 := hb.trans (Real.exp_le_one_iff.mpr (by nlinarith))
      exact mul_le_of_le_one_right (norm_nonneg _) hb1
    have hbd : ∀ᵐ a ∂μ, ∀ v ∈ ball z (s/4), ‖F' v a‖ ≤ (2/s)*‖w a‖ := by
      filter_upwards [hc] with a ha v hv
      change ‖w a * ((-I*(p a:ℂ))*originalU05ConeStripKernel851 s (E a) (p a) v)‖ ≤ (2/s)*‖w a‖
      rw [norm_mul,mul_comm ((2:ℝ)/s)]
      exact mul_le_mul_of_nonneg_left (originalU05ConeStripDerivativeBound851 s (E a) (p a) v hs ha (hbound v hv)) (norm_nonneg _)
    have hd : ∀ᵐ a ∂μ, ∀ v ∈ ball z (s/4), HasDerivAt (F · a) (F' v a) v := by
      apply Eventually.of_forall
      intro a v _
      unfold F F' originalU05ConeStripKernel851
      have hlin : HasDerivAt (fun u : ℂ => -(s:ℂ)*(E a:ℂ)-I*u*(p a:ℂ)) (-I*(p a:ℂ)) v := by
        convert (((hasDerivAt_id v).const_mul I).mul_const (p a:ℂ)).const_sub (-(s:ℂ)*(E a:ℂ)) using 1; ring
      convert (hlin.cexp.const_mul (w a)) using 1; ring
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ε_pos := show 0 < s/4 by positivity) (Eventually.of_forall hm)
      hi hm' hbd (hw.norm.const_mul (2/s)) hd
    exact hres.2.differentiableAt.differentiableWithinAt
  have han := hdiff.analyticOnNhd hn x₀ (mem_ball_self (by positivity))
  have hr : AnalyticAt ℝ G x₀ := han.restrictScalars
  let coeL : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  have hcomp : AnalyticAt ℝ (fun u : ℝ => G (coeL u)) x :=
    AnalyticAt.comp (g:=G) (f:=fun u : ℝ => coeL u) (x:=x) hr (coeL.analyticAt x)
  exact hcomp

#print axioms originalU05ConeStripAnalytic851
end XuGap.NativeSchwartz
