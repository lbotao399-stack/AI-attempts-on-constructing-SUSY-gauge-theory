import ChargeLimit.LayerWave
import ChargeLimit.CompactExchange

/-! Interpret the one-dimensional Fourier synthesis as translated
real vacuum words. The displacements do not change separation at
the exceptional pair. -/
noncomputable section
open Paper MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap
namespace ChargeLimit.Rotation
open Ordered Reconstruction Physical Tubes
variable {k : ℕ} {i j : Fin k} {D : Data}

def moveDates (j : Fin k) (u : ℝ) (f : Fin k → Test) : Fin k → Test :=
  fun a => advance (-(u * date j a)) (f a)

lemma moveDates_swap (hij : i.val+1=j.val) (u : ℝ) (f : Fin k → Test) :
    moveDates j u (f ∘ Equiv.swap i j) = moveDates j u f ∘ Equiv.swap i j := by
  funext a
  simp [moveDates,date_swap hij]

lemma moveDates_pair (hij : i.val+1=j.val) (u : ℝ) {f : Fin k → Test}
    (h : Spacelike (f i) (f j)) : Spacelike (moveDates j u f i) (moveDates j u f j) := by
  intro x hx y hy
  have he := h _ (advance_support hx) _ (advance_support hy)
  have hh (a : X) : (x-a).ofLp - (y-a).ofLp = x.ofLp - y.ofLp :=
    congrArg (fun v : X => v.ofLp) (sub_sub_sub_cancel_right x y a)
  rw [date_eq hij,hh] at he
  exact he

lemma moveDates_fourier (j : Fin k) (u : ℝ) (f : Fin k → Test) :
    modulate (𝓕⁻ (productTest f)) (displacement j u) =
      𝓕⁻ (productTest (moveDates j u f)) := by
  apply (Function.LeftInverse.injective (show Function.LeftInverse (fun f : 𝓢(Bundle k,ℂ) => 𝓕⁻ f)
    (fun f => 𝓕 f) from fourierInv_fourier_eq))
  ext1 x
  simp only [transform_modulate,fourier_fourierInv_eq,product_apply,moveDates,advance_apply,
    PiLp.sub_apply,displacement_apply]

lemma partial_integral (h : Envelope D) (l : Fin k → Paper.Field) (f : Fin k → Test) (j : Fin k) :
    partialMoment D l f j 1 = ∫ u : ℝ, 𝓕 lineTest u * D.moment (tuple l (moveDates j u f)) := by
  rw [partialMoment,slide_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [moveDates_fourier,(envelope_iff.mp h l).moment]

end ChargeLimit.Rotation
