import RegularFactors

/-!
# Smooth factors with a normalized time integral and compact spatial cutoff
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem time_smooth {η : ℝ → ℝ} {χ : (Fin 3 → ℝ) → ℝ} {r : ℝ} {f : Test}
    (e : ∀ x, f x = ((η (x 0) * χ fun k => x k.succ : ℝ) : ℂ))
    (b : ∀ y : Fin 3 → ℝ, ∑ k, y k ^ 2 ≤ r ^ 2 → χ y = 1) :
    ContDiff ℝ ∞ η := by
  have b0 := b 0 (by simpa using sq_nonneg r)
  have tmp : η = fun t => (f (combine t 0)).re := by
    funext t
    rw [e, combine_time, combine_space, b0]
    simp
  rw [tmp]
  exact Complex.reCLM.contDiff.comp ((f.smooth ⊤).comp (smooth_time 0))

theorem regular_space {η : ℝ → ℝ} {χ : (Fin 3 → ℝ) → ℝ} {f : Test}
    (c : HasCompactSupport f)
    (e : ∀ x, f x = ((η (x 0) * χ fun k => x k.succ : ℝ) : ℂ))
    (z : (∫ t, η t) = 1) :
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ := by
  have h : ∃ t, η t ≠ 0 := by
    by_contra! a
    rw [show η = fun _ => 0 from funext a] at z
    simp at z
  obtain ⟨t,u⟩ := h
  have q (y : Fin 3 → ℝ) : f (combine t y) = ((η t * χ y : ℝ) : ℂ) := by
    rw [e, combine_time, combine_space]
  constructor
  · have tmp : χ = fun y => (f (combine t y)).re / η t := by
      funext y
      rw [q, ofReal_re, mul_comm, mul_div_cancel_right₀ _ u]
    rw [tmp]
    exact (Complex.reCLM.contDiff.comp ((f.smooth ⊤).comp (smooth_space t))).div_const _
  · let pr : E4 → Fin 3 → ℝ := fun x k => x k.succ
    have im := c.isCompact.image (show Continuous pr by unfold pr;fun_prop)
    refine im.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ im.isClosed)
    intro y hy
    refine ⟨combine t y,subset_closure ?_,combine_space t y⟩
    change f (combine t y) ≠ 0
    rw [q]
    exact_mod_cast mul_ne_zero u (show χ y ≠ 0 from hy)

#print axioms LocalStress.time_smooth
#print axioms LocalStress.regular_space
end LocalStress
