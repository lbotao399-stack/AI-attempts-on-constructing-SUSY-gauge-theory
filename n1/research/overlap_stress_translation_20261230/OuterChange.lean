import EvenVariation
import Exterior

/-!
# Stability of an action under an exterior perturbation
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem bracket_sub (T : Theory) (f g h : Test) (V W : T.L) :
    bracket T (f-g) h V W = bracket T f h V W - bracket T g h V W := by
  change T.field W (f-g) * T.field V h - T.field (T.par V) h * T.field W (f-g) =
    (T.field W f * T.field V h - T.field (T.par V) h * T.field W f) -
    (T.field W g * T.field V h - T.field (T.par V) h * T.field W g)
  rw [map_sub,sub_mul,mul_sub,sub_sub_sub_comm]

theorem exterior_product {τ r ρ : ℝ} {f g h : Test} (d : InDiamond ρ h)
    (m : 2 * ρ + τ < r) {η : ℝ → ℝ} {χ : (Fin 3 → ℝ) → ℝ}
    (sl : tsupport η ⊆ Set.Icc (-τ) τ)
    (ball : ∀ y : Fin 3 → ℝ, ∑ k, y k ^ 2 ≤ r ^ 2 → χ y = 1)
    (e : ∀ x, f x = ((η (x 0) * χ fun k => x k.succ : ℝ) : ℂ))
    (off : ∀ x, τ < |x 0| → g x = 0)
    (onBall : ∀ x, spaceSq x ≤ r ^ 2 → g x = (η (x 0) : ℂ)) : Spacelike (f-g) h := by
  apply exterior d m
  · intro x t
    have z : η (x 0) = 0 := by
      by_contra nz
      exact (not_le.mpr t) (abs_le.mpr (sl (subset_closure (show x 0 ∈ Function.support η from nz))))
    rw [e, z, off x t, zero_mul, Complex.ofReal_zero]
  · intro x p
    rw [e, onBall x p, ball _ p, mul_one]

#print axioms LocalStress.bracket_sub
#print axioms LocalStress.exterior_product
end LocalStress
