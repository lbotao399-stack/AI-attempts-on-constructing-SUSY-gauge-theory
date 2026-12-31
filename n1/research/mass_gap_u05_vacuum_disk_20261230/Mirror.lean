import SeaDisk.Positive

/-! An even fourth power and imaginary roots persist after canceling an origin factor or an opposite pair. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open scoped ComplexOrder

def Mirrored (P : ℂ[X]) := P.comp (-X) ^ 4 = P ^ 4

def Axial (P : ℂ[X]) := ∀ w : ℂ, P.eval w = 0 → 0 ≤ -(w^2)

theorem Mirrored.opposite (h : Mirrored P) (a : P.eval z = 0) : P.eval (-z) = 0 := by
  have e := congrArg (Polynomial.eval z) h
  rw [eval_pow,eval_comp,eval_neg,eval_X,eval_pow,a] at e
  by_contra b
  exact pow_ne_zero 4 b (e.trans (zero_pow (by decide)))

theorem Mirrored.cancel (p : P ≠ 0) (h : Mirrored P) (e : Mirrored (P*Q)) :
    Mirrored Q := by
  unfold Mirrored at *
  rw [mul_comp,mul_pow,h,mul_pow] at e
  exact mul_left_cancel₀ (pow_ne_zero _ p) e

theorem Axial.tail (h : Axial (P*Q)) : Axial Q :=
  fun w e => h w (by rw [eval_mul,e,mul_zero])

theorem mirror_X : Mirrored X := by
  rw [Mirrored,X_comp]
  ring

theorem mirror_quad (z : ℂ) : Mirrored (X^2+C z) := by
  simp [Mirrored,add_comp,pow_comp]

theorem eval_tail (p : P.eval 1 = (b:ℂ)) (q : 0 < b) (h : 0 ≤ (P*Q).eval 1) :
    0 ≤ Q.eval 1 := by
  simp only [eval_mul,p,Complex.nonneg_iff,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero] at h
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right h.1 q,
    ((mul_eq_zero.mp h.2.symm).resolve_left q.ne').symm⟩

#print axioms SeaDisk.Mirrored
#print axioms SeaDisk.Axial
#print axioms SeaDisk.Mirrored.opposite
#print axioms SeaDisk.Mirrored.cancel
#print axioms SeaDisk.Axial.tail
#print axioms SeaDisk.mirror_X
#print axioms SeaDisk.mirror_quad
#print axioms SeaDisk.eval_tail

end SeaDisk
end
