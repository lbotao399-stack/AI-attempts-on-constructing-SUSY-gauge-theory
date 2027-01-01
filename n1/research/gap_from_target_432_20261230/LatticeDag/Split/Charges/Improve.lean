import Components
import LatticeGap.Final

/-!
# The improvement `(ε_{αb} ∂_{βb'} + ε_{βb} ∂_{αb'}) φ̄`

Linear algebra of vector and bispinor components for `WardMultiplet.lean`: the tensor is antisymmetric, and the equation
(22) of [OA Supercharge algebra, Theorem 2] follows from the gamma trace and the antisymmetry of `Q Q R`.
-/

noncomputable section

open scoped ComplexConjugate

open Complex Matrix GoT GoT.Theory

namespace LatticeDag.WardLabels

/-! ## Algebra of components -/

section algebra

variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem comp_eq {X Y : Fin 4 → M} (h : ∀ a b, ∑ μ, tm μ a b • X μ = ∑ μ, tm μ a b • Y μ) (μ) : X μ = Y μ := by
  have : (fun μ => X μ - Y μ) μ = 0 := LocalStress.components (X := fun μ => X μ - Y μ) (fun a b => by
    simp only [smul_sub, Finset.sum_sub_distrib, h, sub_self]) μ
  exact sub_eq_zero.1 this

end algebra

end LatticeDag.WardLabels
