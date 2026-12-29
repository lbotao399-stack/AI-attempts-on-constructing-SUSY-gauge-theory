import VacuumMomentum

/-!
# Both chiral supercharges annihilate the translation invariant vacuum
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

open LocalStress

theorem charge_right (s : Seed T) (a : Fin 2) (x y : T.U.smooth) :
    ⟪(x : T.H), (T.Q a y : T.H)⟫_ℂ = -⟪(T.Qb a x : T.H), (y : T.H)⟫_ℂ := by
  rw [← inner_conj_symm, ← neg_eq_iff_eq_neg.mpr (s.charge_star a x y), map_neg, inner_conj_symm]

theorem charges (s : Seed T) (ht : ∀ x, T.U.trans x T.Ω = T.Ω) (a : Fin 2) :
    T.Q a T.Ω = 0 ∧ T.Qb a T.Ω = 0 := by
  have k := congrArg (fun v : T.U.smooth => ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ)
    (diagonal_zero s ht a)
  simp only [Submodule.coe_add, Submodule.coe_zero, inner_add_right, inner_zero_right] at k
  rw [charge_right s a T.Ω (T.Qb a T.Ω), s.charge_star a (T.Q a T.Ω) T.Ω] at k
  have e := congrArg Complex.re k
  simp only [Complex.add_re, Complex.neg_re, Complex.zero_re, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow] at e
  change -(Complex.ofReal (‖(T.Qb a T.Ω : T.H)‖ ^ 2)).re +
    -(Complex.ofReal (‖(T.Q a T.Ω : T.H)‖ ^ 2)).re = 0 at e
  rw [Complex.ofReal_re, Complex.ofReal_re] at e
  have l : ‖(T.Q a T.Ω : T.H)‖ = 0 := by nlinarith [sq_nonneg ‖(T.Qb a T.Ω : T.H)‖]
  have r : ‖(T.Qb a T.Ω : T.H)‖ = 0 := by nlinarith [sq_nonneg ‖(T.Q a T.Ω : T.H)‖]
  exact ⟨Subtype.ext (norm_eq_zero.mp l), Subtype.ext (norm_eq_zero.mp r)⟩

#print axioms VacuumBalance.charge_right
#print axioms VacuumBalance.charges
end VacuumBalance
