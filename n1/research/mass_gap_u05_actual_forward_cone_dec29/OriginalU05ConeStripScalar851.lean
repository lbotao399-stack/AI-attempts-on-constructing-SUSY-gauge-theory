import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 150000
open Complex

noncomputable def originalU05ConeStripKernel851 (s E p : ℝ) (z : ℂ) : ℂ :=
  exp (-(s : ℂ) * (E : ℂ) - I * z * (p : ℂ))

theorem originalU05ConeStripKernel_norm851
    (s E p : ℝ) (z : ℂ) (hs : 0 < s) (hc : |p| ≤ E)
    (hz : |z.im| ≤ s/2) :
    ‖originalU05ConeStripKernel851 s E p z‖ ≤ Real.exp (-(s/2)*E) := by
  rw [originalU05ConeStripKernel851, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hm : z.im * p ≤ (s/2)*E := calc
    z.im * p ≤ |z.im * p| := le_abs_self _
    _ = |z.im| * |p| := abs_mul _ _
    _ ≤ (s/2)*E := mul_le_mul hz hc (abs_nonneg _) (by positivity)
  simp only [sub_re,neg_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,
    mul_zero,sub_zero,zero_sub,neg_mul,neg_neg]
  linarith

theorem originalU05ConeStripDerivativeBound851
    (s E p : ℝ) (z : ℂ) (hs : 0 < s) (hc : |p| ≤ E)
    (hz : |z.im| ≤ s/2) :
    ‖(-I * (p:ℂ)) * originalU05ConeStripKernel851 s E p z‖ ≤ 2/s := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hc
  rw [Complex.norm_mul,Complex.norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    |p| * ‖originalU05ConeStripKernel851 s E p z‖ ≤
        E * Real.exp (-(s/2)*E) := mul_le_mul hc
          (originalU05ConeStripKernel_norm851 s E p z hs hc hz) (norm_nonneg _) hE
    _ ≤ 2/s := by
      have hx : (s/2)*E ≤ Real.exp ((s/2)*E) := by
        have := Real.add_one_le_exp ((s/2)*E)
        linarith
      rw [show -(s/2)*E = -((s/2)*E) by ring,Real.exp_neg]
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hs).mpr
      nlinarith

#print axioms originalU05ConeStripKernel_norm851
#print axioms originalU05ConeStripDerivativeBound851
end XuGap.NativeSchwartz
