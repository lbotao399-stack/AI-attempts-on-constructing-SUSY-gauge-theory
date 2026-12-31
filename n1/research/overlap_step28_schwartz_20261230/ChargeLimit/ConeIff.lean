import ChargeLimit.Halfspace
import ChargeLimit.PauliRegion

/-! The joint forward spectrum is equivalent to scalar Pauli
inequalities, on any invariant dense differentiable domain. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.Spectral

lemma cone_form {a b c d : ℝ} (ht : 0 ≤ a+b) (hd : c^2+d^2 ≤ a*b) (x y : ℂ) :
    0 ≤ form a b c d x y := by
  have ha : 0 ≤ a := by
    by_contra! h
    have hb : 0 < b := by linarith
    nlinarith [mul_neg_of_neg_of_pos h hb,sq_nonneg c,sq_nonneg d]
  rcases ha.eq_or_lt with h|h
  · subst a
    have hc : c = 0 := by nlinarith [sq_nonneg c,sq_nonneg d]
    have hd' : d = 0 := by nlinarith [sq_nonneg c,sq_nonneg d]
    have hb : 0 ≤ b := by linarith
    simp only [form,hc,hd',zero_mul,add_zero,zero_add,mul_zero,sub_zero]
    positivity
  · apply nonneg_of_mul_nonneg_right _ h
    have he : a * form a b c d x y =
        (a*x.re-c*y.re-d*y.im)^2 + (a*x.im-c*y.im+d*y.re)^2 +
          (a*b-(c^2+d^2))*(y.re^2+y.im^2) := by
      unfold form
      ring
    rw [he]
    have hp := sub_nonneg.mpr hd
    positivity

lemma cone_iff (p : Fin 4 → ℝ) :
    (0 ≤ p 3 ∧ 0 ≤ lorentzForm p p) ↔ ∀ u, Rep.Half (spin u) p := by
  refine ⟨?_,cone p⟩
  rintro ⟨ht,hp⟩ u
  have he : u = ![u 0,u 1] := by ext i; fin_cases i <;> rfl
  unfold Rep.Half
  rw [he,spin_weight]
  apply cone_form
  · linarith
  · simp [lorentzForm,metric,Fin.sum_univ_four,show (0:Fin 4) ≠ 3 by decide,
      show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 3 by decide] at hp
    linarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : Rep H} {D : Submodule ℂ H}

theorem Rep.Core.cone_iff (C : R.Core D) :
    R.Supported (fun p => 0 ≤ p 3 ∧ 0 ≤ lorentzForm p p) ↔ ∀ u, C.Nonnegative (spin u) := by
  constructor
  · intro h u
    apply (C.halfspace_iff _).mp
    exact fun f hf => h f (fun p hp => hf p ((Spectral.cone_iff p).mp hp u))
  · intro h f hf
    exact C.support f (fun p hp => hf p (cone p (fun u => hp _ (h u))))

end ChargeLimit.Spectral
