import ChargeLimit.FreeSpin

/-! Taking the chirality block of the old-frame Majorana covariance
−γ·x Cₒ⁻¹ /(π² |x|⁴) gives exactly the propagator used in the
charged contractions. The same-chirality blocks vanish. -/
noncomputable section
open Paper Matrix
open scoped Real
namespace ChargeLimit.Free

def fullKernel (x : X) : Dirac :=
  ((π:ℂ)^2 * (‖x‖:ℂ)^4)⁻¹ • (-(∑ μ, (x μ:ℂ) • Paper.gamma μ) * oldC⁻¹)

abbrev up (i : Fin 2) : Fin 4 := Fin.castAdd 2 i
abbrev down (i : Fin 2) : Fin 4 := Fin.natAdd 2 i

lemma oldC_cross (i j : Fin 2) : oldC⁻¹ (down i) (up j) = 0 ∧ oldC⁻¹ (up i) (down j) = 0 := by
  rw [oldC_inverse]
  fin_cases i <;> fin_cases j <;> exact ⟨rfl,rfl⟩

lemma gamma_same (μ : Fin 4) (i j : Fin 2) :
    Paper.gamma μ (up i) (up j) = 0 ∧ Paper.gamma μ (down i) (down j) = 0 := by
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> exact ⟨rfl,rfl⟩

lemma component (x : X) (i j : Fin 4) :
    fullKernel x i j =
      ((π:ℂ)^2 * (‖x‖:ℂ)^4)⁻¹ * (
        (∑ k : Fin 2, -(∑ μ, (x μ:ℂ) * Paper.gamma μ i (up k)) * oldC⁻¹ (up k) j) +
        (∑ k : Fin 2, -(∑ μ, (x μ:ℂ) * Paper.gamma μ i (down k)) * oldC⁻¹ (down k) j)) := by
  simp only [fullKernel,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.neg_apply,
    Matrix.sum_apply]
  simp only [Fin.sum_univ_two,Fin.sum_univ_four]
  rw [add_assoc (_ + _) _ _]
  rfl

theorem same_vanish (x : X) (i j : Fin 2) :
    fullKernel x (up i) (up j) = 0 ∧ fullKernel x (down i) (down j) = 0 := by
  constructor
  · rw [component]
    simp only [mul_zero,zero_mul,Finset.sum_const_zero,add_zero,neg_zero,
      show ∀ a b c, Paper.gamma a (up b) (up c) = 0 from fun a b c => (gamma_same a b c).1,
      show ∀ a b, oldC⁻¹ (down a) (up b) = 0 from fun a b => (oldC_cross a b).1]
  · rw [component]
    simp only [mul_zero,zero_mul,Finset.sum_const_zero,add_zero,neg_zero,
      show ∀ a b c, Paper.gamma a (down b) (down c) = 0 from fun a b c => (gamma_same a b c).2,
      show ∀ a b, oldC⁻¹ (up a) (down b) = 0 from fun a b => (oldC_cross a b).2]

theorem block_kernel (x : X) (i j : Fin 2) :
    fullKernel x (down i) (up j) = propagator x i j := by
  rw [component]
  simp only [show ∀ a b, oldC⁻¹ (down a) (up b) = 0 from fun a b => (oldC_cross a b).1,mul_zero,Finset.sum_const_zero,add_zero,
    propagator,slash,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.neg_apply,Matrix.sum_apply]
  rfl

end ChargeLimit.Free
