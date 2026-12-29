import XuGap.Sprint10Duhamel

/-!
Integrated Duhamel error, with the first two absolute Fourier moments.
A kernel coefficient may be complex scalar multiplication represented
inside a real Banach algebra. No simultaneous diagonalization is assumed.
-/

noncomputable section
namespace XuGap.Sprint10
open MeasureTheory Filter

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

def firstMoment (w : ℝ → E) := ∫ t : ℝ, ‖w t‖ * |t|
def secondMoment (w : ℝ → E) := ∫ t : ℝ, ‖w t‖ * t^2

def fourierDefect (w : ℝ → E) (H Q X Y : E) :=
  ∫ t : ℝ, w t * (∫ u in (0 : ℝ)..1, t • defect H Q X Y t (t*u))

theorem fourier_bound (w : ℝ → E) (H Q X Y : E)
    (hu : ∀ s, ‖wave H s‖ ≤ 1)
    (h₁ : Integrable (fun t : ℝ => ‖w t‖ * |t|))
    (h₂ : Integrable (fun t : ℝ => ‖w t‖ * t^2)) :
    ‖fourierDefect w H Q X Y‖ ≤ firstMoment w * ‖Y - Q * X‖ +
      secondMoment w / 2 * ‖H * Q - Q * H‖ * ‖X‖ := by
  let a := ‖Y - Q * X‖
  let b := ‖H * Q - Q * H‖ * ‖X‖ / 2
  have h : Integrable (fun t => ‖w t‖ * |t| * a + ‖w t‖ * t^2 * b) :=
    (h₁.mul_const a).add (h₂.mul_const b)
  unfold fourierDefect
  refine (norm_integral_le_of_norm_le h (Eventually.of_forall fun t => ?_)).trans ?_
  · apply (norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_left (duhamel_bound H Q X Y hu t) (norm_nonneg _)).trans
    unfold a b
    exact le_of_eq (by ring)
  · rw [integral_add (h₁.mul_const a) (h₂.mul_const b), integral_mul_const, integral_mul_const]
    unfold firstMoment secondMoment a b
    exact le_of_eq (by ring)

theorem fourier_commutator (w : ℝ → E) (H Q : E)
    (hu : ∀ s, ‖wave H s‖ ≤ 1)
    (h₁ : Integrable (fun t : ℝ => ‖w t‖ * |t|)) :
    ‖∫ t : ℝ, w t * (wave H t * Q - Q * wave H t)‖ ≤
      firstMoment w * ‖H * Q - Q * H‖ := by
  unfold firstMoment
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (h₁.mul_const _)
  refine Eventually.of_forall fun t => ?_
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_left (wave_commutator H Q hu t) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

end XuGap.Sprint10
#print axioms XuGap.Sprint10.fourier_bound
#print axioms XuGap.Sprint10.fourier_commutator
