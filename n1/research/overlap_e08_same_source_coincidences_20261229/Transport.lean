import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

open Finset

/-- Physical Ward identity evaluated along a change of sources.
    The integrated factor h is multiplied on the left. -/
theorem flow {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedRing E] [NormedAlgebra ℝ E]
    (z : ℝ → V) (h b : ℝ → E) (ξ : V) (X : ℝ → V) (Z : V → E)
    (d : ℝ → V →L[ℝ] E)
    (initial : h 0 = 1)
    (dz : ∀ s, HasDerivAt z (ξ - X s) s)
    (dh : ∀ s, HasDerivAt h (-(h s * b s)) s)
    (dZ : ∀ s, HasFDerivAt Z (d s) (z s))
    (ward : ∀ s, d s ξ = d s (X s) + b s * Z (z s)) :
    h 1 * Z (z 1) = Z (z 0) := by
  have const : ∀ s : ℝ, HasDerivAt (fun t => h t * Z (z t)) 0 s := by
    intro s
    have m := (dh s).mul ((dZ s).comp_hasDerivAt s (dz s))
    rw [map_sub, ward s, add_sub_cancel_left, Function.comp_apply, neg_mul,
      mul_assoc, neg_add_cancel] at m
    exact m
  have hl := is_const_of_deriv_eq_zero
    (f := fun t => h t * Z (z t)) (fun t => (const t).differentiableAt)
    (fun t => (const t).deriv) 1 0
  simpa only [initial, one_mul] using hl

theorem relative_contact (q : ℝ) (hq : q ≠ 0) : q * q⁻¹ - 1 = 0 := by
  rw [mul_inv_cancel₀ hq, sub_self]

theorem six_contact (q : ℝ) (hq : q ≠ 0) (e : Fin 6 → ℝ)
    (he : ∑ i, e i = q - 1) : (∑ i, e i / q) - 1 + q⁻¹ = 0 := by
  rw [← sum_div, he, sub_div, div_self hq, one_div]
  ring

theorem two_roots {V : Type*} [AddCommGroup V] [Module ℝ V] (X : V →ₗ[ℝ] V)
    (x u v : V) :
    (2 : ℝ) • X (x + u - (1/2 : ℝ) • v) = X (x+u-v) + X (x+u) := by
  rw [← map_smul, ← map_add]
  congr 1
  rw [smul_sub, ← mul_smul, show (2 : ℝ) * (1/2 : ℝ) = 1 by norm_num,
    one_smul, two_smul]
  abel

variable {R E P : Type*} [AddCommGroup R] [AddCommGroup E] [AddCommGroup P]

/-- S is the physical comparison direction, C the profile transferred.
    Nonlinearity of the formal changes Z, H and T is allowed. -/
def changed (C : R →+ P) (S : R →+ E) (Z : E → R → ℝ)
    (H : P → E → ℝ) (T : P → E → E) (x : E) (r : R) : ℝ :=
  H (C r) (x + S r) * Z (T (C r) (x + S r) - S r) r

theorem direction (C : R →+ P) (S : R →+ E) (Z : E → R → ℝ)
    (H : P → E → ℝ) (T : P → E → E)
    (x : E) (r u : R) (ker : C u = 0) :
    changed C S Z H T (x - S u) (r + u) =
      H (C r) (x + S r) * Z ((T (C r) (x + S r) - S r) - S u) (r + u) := by
  unfold changed
  rw [map_add, map_add, ker, add_zero, show x - S u + (S r + S u) = x + S r by abel,
    sub_add_eq_sub_sub]

theorem retained_identity (C : R →+ P) (S : R →+ E) (Z : E → R → ℝ)
    (H : P → E → ℝ) (T : P → E → E)
    (x : E) (r u : R) (ker : C u = 0)
    (residual : ∀ y, Z (y - S u) (r + u) = Z y r) :
    changed C S Z H T (x - S u) (r + u) = changed C S Z H T x r := by
  rw [direction C S Z H T x r u ker, residual]
  rfl

#print axioms Overlap.CoincidentSource.flow
#print axioms Overlap.CoincidentSource.relative_contact
#print axioms Overlap.CoincidentSource.six_contact
#print axioms Overlap.CoincidentSource.two_roots
#print axioms Overlap.CoincidentSource.changed
#print axioms Overlap.CoincidentSource.direction
#print axioms Overlap.CoincidentSource.retained_identity

end Overlap.CoincidentSource
