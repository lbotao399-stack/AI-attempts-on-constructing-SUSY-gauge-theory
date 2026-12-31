import ChargeLimit.JetStep
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The heat gap controls all spatial derivatives, uniformly
on the entire spatial line. Only one of the two words needs
to belong to the positive derivative subspace. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Jets
open Complex
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r c : ℝ}
variable {H P : D →ₗ[ℂ] D} {a : Three} {x y : D} {j k m n : ℕ}
variable {L : Submodule ℂ D}

namespace Motion
variable (b : Motion G S H P a)
include b

lemma shifted_iterate (q : Positive G S H P L) (hx : x ∈ L)
    (ht : 0 < t) (u : Three) (n : ℕ) (C : Carrier G) :
    ‖C.eval (S t u (P^[n] x))‖ ≤ (2*n/t)^n * ‖C.eval x‖ := by
  by_cases hn : n = 0
  · simpa [hn] using b.shifts.contract C ht u x
  have hp : 0 < (2:ℝ)*n := by positivity
  have hs : 0 < t/(2*n) := div_pos ht hp
  rw [← inv_div,inv_pow,le_inv_mul_iff₀ (pow_pos hs _)]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,← C.square,← C.square,b.shifts.collapse ht]
  have h := b.iterate q hx ht hs n
  rw [mul_div_cancel₀ _ hp.ne'] at h
  exact h.trans (b.heat_le ht x)

theorem derivative (ht : 0 < t) (x y : D) (n : ℕ) :
    iteratedDeriv n (orbitEntry G S t a y x) =
      fun r => Complex.I ^ n * orbitEntry G S t a y (P^[n] x) r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply',pow_succ]
    ext1 r
    rw [mul_assoc]
    exact ((b.space t ht y (P^[n] x) r).const_mul (Complex.I ^ n)).deriv

theorem smooth (ht : 0 < t) (x y : D) : ContDiff ℝ ∞ (orbitEntry G S t a y x) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [b.derivative ht]
  exact fun r => ((b.space t ht y (P^[n] x) r).const_mul (Complex.I ^ n)).differentiableAt

theorem estimate (q : Positive G S H P L) (hx : x ∈ L)
    (ht : 0 < t) (y : D) (n : ℕ) (r : ℝ) (C : Carrier G) :
    ‖iteratedDeriv n (orbitEntry G S t a y x) r‖ ≤
      ‖C.eval y‖ * ‖C.eval x‖ * (2*n/t)^n := by
  rw [b.derivative ht,norm_mul,norm_pow,norm_I,one_pow,one_mul,
    orbitEntry,← C.form,mul_assoc,mul_comm ‖C.eval x‖]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (b.shifted_iterate q hx ht _ n C) (norm_nonneg _))

end Motion
end ChargeLimit.Heat.Jets
