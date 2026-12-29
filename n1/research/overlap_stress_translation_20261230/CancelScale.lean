import VariationDensity

/-!
# Invert the spinor equations after cancellation
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem cancel_scale {M : Type} [AddCommGroup M] [Module ℂ M] {a : ℝ}
    (ha : 0 < a) {x y : M}
    (e : (-2 * (a:ℂ)) • x = -(a:ℂ) • y + -(a:ℂ) • y) : x = y := by
  have b : (-2 * (a:ℂ)) • (x-y) = 0 := by
    rw [smul_sub, e]
    module
  have h : (-2 * (a:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast ha.ne')
  exact sub_eq_zero.mp ((smul_eq_zero.mp b).resolve_left h)

theorem translate_components {M : Type} [AddCommGroup M] [Module ℂ M]
    {X Y : Fin 4 → M} (s : ∀ a b : Fin 2,
      ∑ ν, pauli ν a b • X ν = ∑ ν, pauli ν a b • Y ν) :
    ∀ ν, X ν = Y ν := by
  have h : ∀ a b : Fin 2, ∑ μ, pauli μ a b • (X μ - Y μ) = 0 := by
    intro a b
    simp only [smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (s a b)
  exact fun ν => sub_eq_zero.mp (pauli_injective (X := fun μ => X μ - Y μ) h ν)

#print axioms LocalStress.cancel_scale
#print axioms LocalStress.translate_components
end LocalStress
