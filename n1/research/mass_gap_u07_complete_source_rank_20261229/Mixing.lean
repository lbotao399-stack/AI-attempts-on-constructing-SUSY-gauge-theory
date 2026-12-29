import VacuumRank.Capacity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Determinant expansion in two channels. Keeping the power of a
single marker groups exactly the assignments of that channel count. -/

namespace VacuumRank

open Polynomial
variable {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)

noncomputable def patch (s : Finset n) : Matrix n n ℂ :=
  Matrix.of (s.piecewise A.row B.row)

theorem patch_capacity (s : Finset n) (h : (patch A B s).det ≠ 0) : s.card ≤ A.rank := by
  let b : s → (n → ℂ) := fun i => (patch A B s).row i
  have hi : LinearIndependent ℂ b :=
    (Matrix.linearIndependent_rows_of_det_ne_zero h).comp (fun i : s => (i : n))
      Subtype.val_injective
  have hb : Set.range b ⊆ Set.range A.row := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, (Finset.piecewise_eq_of_mem s A.row B.row i.property).symm⟩
  rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe s, ← finrank_span_eq_card hi]
  exact Submodule.finrank_mono (Submodule.span_mono hb)

noncomputable def pencil : ℂ[X] :=
  ∑ s : Finset n, X ^ s.card * C (patch A B s).det

theorem pencil_bound : (pencil A B).natDegree ≤ A.rank := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s _
  by_cases h : (patch A B s).det = 0
  · simp [h]
  · exact Polynomial.natDegree_mul_le.trans (by
      rw [natDegree_X_pow, natDegree_C, Nat.add_zero]
      exact patch_capacity A B s h)

theorem pencil_eval (z : ℂ) : (pencil A B).eval z = (z • A + B).det := by
  let F := (Matrix.detRowAlternating (n := n) (R := ℂ)).toMultilinearMap
  unfold pencil
  rw [eval_finset_sum]
  change _ = F ((fun i => z • A.row i) + B.row)
  rw [F.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : s.piecewise (fun i => z • A.row i) B.row =
      s.piecewise (fun i => z • (s.piecewise A.row B.row) i) (s.piecewise A.row B.row) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [he, F.map_piecewise_smul (fun _ => z) (s.piecewise A.row B.row) s]
  rw [eval_mul, eval_pow, eval_X, eval_C, Finset.prod_const, smul_eq_mul]
  rfl

theorem channel_bound (p : ℂ[X]) (hp : ∀ z : ℂ, p.eval z ^ 2 = (z • A + B).det) :
    2 * p.natDegree ≤ A.rank := by
  have h : p ^ 2 = pencil A B := Polynomial.funext fun z => by
    rw [eval_pow, hp, pencil_eval]
  rw [← Polynomial.natDegree_pow, h]
  exact pencil_bound A B

theorem channel_zero (p : ℂ[X]) (hp : ∀ z : ℂ, p.eval z ^ 2 = (z • A + B).det)
    (i : ℕ) (hi : A.rank < 2*i) : p.coeff i = 0 := by
  have := channel_bound A B p hp
  exact coeff_eq_zero_of_natDegree_lt (by omega)

end VacuumRank

#print axioms VacuumRank.patch
#print axioms VacuumRank.patch_capacity
#print axioms VacuumRank.pencil
#print axioms VacuumRank.pencil_bound
#print axioms VacuumRank.pencil_eval
#print axioms VacuumRank.channel_bound
#print axioms VacuumRank.channel_zero
