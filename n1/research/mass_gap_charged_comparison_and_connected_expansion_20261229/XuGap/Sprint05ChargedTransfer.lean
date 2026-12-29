import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

/-! Two-sided weak-row transfer identities. P is the plus detector, F the
additional localized detector and W₀, W₁ the orthogonal range projections.
The star is the adjoint. Only the displayed projection identities are used. -/

namespace XuGap.Sprint05

variable {R : Type*} [Ring R]

theorem charged_columns (Q₀ Q₁ W₀ W₁ : R) (h1 : W₁ * Q₁ = Q₁)
    (h0 : Q₀ * W₀ = W₀) (hread : Q₀ * Q₁ = Q₀) :
    Q₁ - Q₀ = (1 - Q₀) * (W₁ - W₀) * Q₁ := by
  rw [sub_mul, one_mul, mul_sub, h0]
  calc
    _ = W₁ * Q₁ - Q₀ * (W₁ * Q₁) := by rw [h1, hread]
    _ = _ := by noncomm_ring

theorem charged_rows [StarRing R] (Q₀ Q₁ W₀ W₁ P F : R)
    (h0 : W₀ * Q₀ = Q₀) (h1 : Q₁ * W₁ = W₁) (hread : P * Q₀ = P)
    (hcap : Q₁ * (P + F) = Q₁)
    (hp : star P = P) (hf : star F = F)
    (hp0 : star W₀ = W₀) (hp1 : star W₁ = W₁) :
    P * star Q₁ = star Q₀ *
      (W₁ - W₁ * F * star Q₁ - (W₁ - W₀) * P * star Q₁) := by
  have h0' := congrArg star h0
  have h1' := congrArg star h1
  have hr' := congrArg star hread
  have hc' := congrArg star hcap
  rw [star_mul, hp0] at h0'
  rw [star_mul, hp1] at h1'
  rw [star_mul, hp] at hr'
  rw [star_mul, star_add, hp, hf] at hc'
  have heq : W₁ - W₁ * F * star Q₁ - (W₁ - W₀) * P * star Q₁ =
      W₀ * P * star Q₁ := by
    calc
      _ = W₁ - W₁ * ((P + F) * star Q₁) + W₀ * P * star Q₁ := by noncomm_ring
      _ = _ := by rw [hc', h1', sub_self, zero_add]
  rw [heq, ← mul_assoc, ← mul_assoc, h0', hr']

end XuGap.Sprint05

#print axioms XuGap.Sprint05.charged_columns
#print axioms XuGap.Sprint05.charged_rows
