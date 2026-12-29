import Components

/-!
# Spinor components detect membership in any submodule
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem recover {M : Type} [AddCommGroup M] [Module ℂ M]
    (E : Submodule ℂ M) (X : Fin 4 → M)
    (h : ∀ a b : Fin 2, ∑ μ, tm μ a b • X μ ∈ E) (μ : Fin 4) : X μ ∈ E := by
  have w (a b : Fin 2) : E.mkQ (∑ j, tm j a b • X j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (h a b)
  have z : ∀ a b, ∑ j, tm j a b • E.mkQ (X j) = 0 := by
    intro a b
    simpa only [map_sum, map_smul] using w a b
  exact (Submodule.Quotient.mk_eq_zero _).mp (components (X := fun j => E.mkQ (X j)) z μ)

#print axioms CurrentBalance.recover
end CurrentBalance
