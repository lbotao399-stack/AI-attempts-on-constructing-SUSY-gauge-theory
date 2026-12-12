import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Exact finite algebra for R161's sphere tangent-matching and strip.
The conditional Bochner, compact integrations, and signed matching are analytic arguments. -/
namespace ThermalStrip161

theorem tangent_cancels {g d : ℚ} (h : d = g) :
    d - g = 0 := sub_eq_zero.mpr h

theorem gap_after_hess_subtraction (c beta H energy total : ℚ)
    (hE : 0 ≤ energy) (hH : 2 * H ≤ c * beta / 2)
    (hb : c * beta * energy - 2 * H * energy ≤ total) :
    c * beta / 2 * energy ≤ total := by
  have hh := mul_le_mul_of_nonneg_right hH hE
  linarith

theorem variance_after_center (H beta j v grad : ℚ)
    (hβ : 0 < beta) (h₁ : beta * v ≤ grad)
    (h₂ : beta * grad ≤ H ^ 2 * j) :
    beta ^ 2 * v ≤ H ^ 2 * j := by
  have hh := mul_le_mul_of_nonneg_left h₁ (le_of_lt hβ)
  calc
    beta ^ 2 * v = beta * (beta * v) := by ring
    _ ≤ beta * grad := hh
    _ ≤ H ^ 2 * j := h₂

theorem uniform_product_cap (c : ℚ) (hc : 0 ≤ c) (weights : List ℚ)
    (hh : ∀ x ∈ weights, 0 ≤ x ∧ x ≤ c) :
    weights.prod ≤ c ^ weights.length := by
  induction weights with
  | nil => simp
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ c :=
      fun y hy => hh y (by simp [hy])
    have hx := hh x (by simp)
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul hx.2 (ih hxs) (List.prod_nonneg (fun y hy => (hxs y hy).1)) hc

theorem projected_strip_set_never_shares_face
    {j left right : ℕ} (h : left ≠ right) :
    ¬ (left = j ∧ right = j) := by
  rintro ⟨h₁, h₂⟩
  exact h (h₁.trans h₂.symm)

theorem adjoint_chord (chi normSq : ℚ)
    (h : normSq = 6 - 2 * chi) :
    normSq + 2 * chi = 6 := by linarith

theorem remainder_average_identity (pi : ℚ)
    (v2 chi : ℚ) (hv : v2 = pi ^ 2 / 12 + 1 / 2) (hχ : chi = 0) :
    chi - 3 + 4 * v2 = pi ^ 2 / 3 - 1 := by rw [hv,hχ]; ring

#print axioms tangent_cancels
#print axioms gap_after_hess_subtraction
#print axioms variance_after_center
#print axioms uniform_product_cap
#print axioms projected_strip_set_never_shares_face
#print axioms adjoint_chord
#print axioms remainder_average_identity
end ThermalStrip161
