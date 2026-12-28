import Mathlib

namespace XuGap.MagneticLandauGaussian947
open MeasureTheory

/-- The scalar magnetic oscillator after Fourier residue gluing:
L_a f = f' + a x f. A differentiable complex-valued null function is
exactly the Gaussian multiple; this is the actual integrating-factor
argument, without an index theorem. -/
theorem gaussian_kernel
    (a : ℝ) (f : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f ((-(a*x)) • f x) x) (x : ℝ) :
    f x = Real.exp (-(a/2)*x^2) • f 0 := by
  have hquad (t : ℝ) :
      HasDerivAt (fun y : ℝ => (a/2)*y^2) (a*t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (a/2) using 1
    ring
  let F : ℝ → ℂ := fun y => Real.exp ((a/2)*y^2) • f y
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    have h := (hquad t).exp.smul (hf t)
    convert h using 1
    rw [smul_smul, ←add_smul]
    have he : Real.exp ((a/2)*t^2) * -(a*t) +
        Real.exp ((a/2)*t^2)*(a*t) = 0 := by ring
    rw [he,zero_smul]
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) x 0
  have hF0 : F 0 = f 0 := by simp [F]
  have hFx : F x = f 0 := hconst.trans hF0
  calc
    f x = Real.exp (-(a/2)*x^2) • F x := by
      change f x = Real.exp (-(a/2)*x^2) •
        (Real.exp ((a/2)*x^2) • f x)
      rw [smul_smul,←Real.exp_add]
      have he : -(a/2)*x^2+(a/2)*x^2=0 := by ring
      rw [he,Real.exp_zero,one_smul]
    _ = _ := by rw [hFx]

/-- Every Gaussian multiple solves the oscillator equation. -/
theorem gaussian_is_kernel (a : ℝ) (v : ℂ) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (-(a/2)*y^2) • v)
      ((-(a*x)) • (Real.exp (-(a/2)*x^2) • v)) x := by
  have hquad : HasDerivAt (fun y : ℝ => -(a/2)*y^2) (-(a*x)) x := by
    convert ((hasDerivAt_id' x).pow 2).const_mul (-(a/2)) using 1
    ring
  convert hquad.exp.smul_const v using 1
  rw [smul_smul,mul_comm]

/-- Exact squared L² density of the Gaussian multiple. -/
theorem gaussian_norm_sq (a x : ℝ) (v : ℂ) :
    ‖Real.exp (-(a/2)*x^2) • v‖^2 =
      Real.exp (-a*x^2)*‖v‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,
    pow_two,←Real.exp_add]
  congr 2
  ring

theorem gaussian_L2 (a : ℝ) (ha : 0 < a) (v : ℂ) :
    Integrable (fun x : ℝ => ‖Real.exp (-(a/2)*x^2) • v‖^2) := by
  simp_rw [gaussian_norm_sq]
  exact (integrable_exp_neg_mul_sq ha).mul_const _

/-- The formal adjoint oscillator f' - a x f has no nonzero smooth L²
kernel when a>0. This is the actual growing-Gaussian exclusion. -/
theorem adjoint_kernel_zero (a : ℝ) (ha : 0 < a) (f : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f ((a*x) • f x) x)
    (hL2 : Integrable (fun x : ℝ => ‖f x‖^2)) :
    ∀ x, f x = 0 := by
  have hf' (x : ℝ) : HasDerivAt f ((-((-a)*x)) • f x) x := by
    simpa using hf x
  have hgauss := gaussian_kernel (-a) f hf'
  by_cases h0 : f 0 = 0
  · intro x
    rw [hgauss x,h0,smul_zero]
  · have hn : ‖f 0‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
    have heq : (fun x : ℝ => ‖f x‖^2) =
        (fun x : ℝ => Real.exp (-(-a)*x^2)*‖f 0‖^2) := by
      funext x
      rw [hgauss x,gaussian_norm_sq]
    rw [heq] at hL2
    have hI := hL2.mul_const (‖f 0‖^2)⁻¹
    have he : Integrable (fun x : ℝ => Real.exp (-(-a)*x^2)) := by
      convert hI using 1
      funext x
      rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
    have hh := integrable_exp_neg_mul_sq_iff.mp he
    linarith

end XuGap.MagneticLandauGaussian947

#print axioms XuGap.MagneticLandauGaussian947.gaussian_kernel
#print axioms XuGap.MagneticLandauGaussian947.gaussian_is_kernel
#print axioms XuGap.MagneticLandauGaussian947.gaussian_norm_sq
#print axioms XuGap.MagneticLandauGaussian947.gaussian_L2
#print axioms XuGap.MagneticLandauGaussian947.adjoint_kernel_zero
