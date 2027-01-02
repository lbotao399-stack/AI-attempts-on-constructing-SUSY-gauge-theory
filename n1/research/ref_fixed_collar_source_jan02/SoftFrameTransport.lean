import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Complex.Basic

/-! The zero-step soft physical density is a gauge-invariant scalar times
a ket, with ket covariance needed only on the support of that scalar.
No running-threshold hard support is assumed. -/
section
variable {X E : Type*} [AddCommMonoid E] [Module ℂ E]
theorem soft_frame_transport (g : X → X) (T : E →ₗ[ℂ] E)
    (w : X → ℂ) (ket : X → E) (hw : ∀ x, w (g x) = w x)
    (hket : ∀ x, w x ≠ 0 → ket (g x) = T (ket x)) :
    ∀ x, w (g x) • ket (g x) = T (w x • ket x) := by
  intro x
  rw [hw x]
  by_cases h : w x = 0
  · simp [h]
  · rw [hket x h, map_smul]

#print axioms soft_frame_transport
end
