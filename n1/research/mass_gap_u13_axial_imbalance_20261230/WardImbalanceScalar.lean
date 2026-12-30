import XuGap.WardImbalanceCancel
import XuGap.WardImbalanceRotate
import XuGap.WardImbalanceAngles

/-!
# The complex quadratic multiplier on a hyperbola and a phase circle
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

def counter (A B z : ℂ) :=
  A * (Complex.exp (2*z)-1) + B * (Complex.exp (-(2*z))-1)

theorem counter_real (A B : ℂ) (s : ℝ) :
    (counter A B s).re = quadratic A.re B.re s := by
  have h (x : ℝ) : Complex.exp (2*(x:ℂ)) = ((Real.exp x ^ 2 : ℝ):ℂ) := by
    rw [two_mul,Complex.exp_add]
    push_cast
    ring
  unfold counter quadratic
  rw [h,show -(2*(s:ℂ)) = 2*((-s:ℝ):ℂ) by push_cast; ring,h]
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_im,Complex.one_re,
    sub_zero,mul_zero]

theorem phase_counter (A B : ℂ) (s : ℝ) :
    (counter A B (angle s)).re + (counter A B (angle (-s))).re =
      -2*damping s*(A.re+B.re) := by
  have h (x : ℝ) : 2*angle x = ((2*x:ℝ):ℂ)*Complex.I := by
    unfold angle
    push_cast
    ring
  have hl : 2*angle (-s) = -(2*angle s) := by
    unfold angle
    push_cast
    ring
  unfold counter damping
  rw [hl,neg_neg,h]
  have he : -(((2*s:ℝ):ℂ)*Complex.I) = ((-(2*s):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he]
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im,
    Real.cos_neg,Real.sin_neg]
  ring

#print axioms XuGap.WardImbalance.counter
#print axioms XuGap.WardImbalance.counter_real
#print axioms XuGap.WardImbalance.phase_counter

end XuGap.WardImbalance
