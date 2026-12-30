import EuhClaim
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The bounded Fourier–Laplace integrand and its derivative inside the upper half-plane
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open ChiralValues
open EuclideanEnergy Complex
namespace EuclideanHeat
variable {T : Theory}

def wave (z : ℂ) (p : E4) : ℂ :=
  Complex.exp (z * (I * ↑(max (p 0) 0)))

theorem wave_norm (z : ℂ) (p : E4) :
    ‖wave z p‖ = Real.exp (-(z.im * max (p 0) 0)) := by
  rw [wave,norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem wave_le {z : ℂ} (h : 0 ≤ z.im) (p : E4) : ‖wave z p‖ ≤ 1 := by
  rw [wave_norm,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg h (le_max_right _ _))

theorem wave_deriv (z : ℂ) (p : E4) :
    HasDerivAt (fun w => wave w p) (wave z p * (I * ↑(max (p 0) 0))) z := by
  simpa [wave] using ((hasDerivAt_id z).mul_const (I * ↑(max (p 0) 0))).cexp

theorem derivative_bound {z : ℂ} {δ : ℝ} (d : 0 < δ) (h : δ ≤ z.im) (p : E4) :
    ‖wave z p * (I * ↑(max (p 0) 0))‖ ≤ 1 / δ := by
  let a := max (p 0) 0
  have ap : 0 ≤ a := le_max_right _ _
  rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg ap,
    wave_norm,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ d]
  have k := Real.add_one_le_exp (z.im * a)
  change a * δ ≤ Real.exp (z.im * a)
  linarith [mul_le_mul_of_nonneg_left h ap]

#print axioms EuclideanHeat.wave
#print axioms EuclideanHeat.wave_norm
#print axioms EuclideanHeat.wave_le
#print axioms EuclideanHeat.wave_deriv
#print axioms EuclideanHeat.derivative_bound
end EuclideanHeat
