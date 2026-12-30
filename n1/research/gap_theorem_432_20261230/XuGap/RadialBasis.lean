import Mathlib

/-!
# Independent radial functions separate all rows of a finite tensor table

One may choose a basis of the finite-dimensional space of radial germs.
There is no topology on the algebraic output field space.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate ENNReal Classical

namespace XuGap

variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

variable {n : ℕ} {c : Fin n → ℝ → ℂ}

theorem output_ext {v w : V} (h : ∀ k : V →ₗ[ℂ] ℂ, k v = k w) : v = w := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro k
  rw [map_sub,h,sub_self]

end XuGap
