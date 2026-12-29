import VacuumRank.Capacity
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-! Exact Schur identities for the complete block, including the
massive real part. The statement uses twice the real part throughout. -/

namespace VacuumRank

open Matrix
open scoped ComplexOrder

variable {ι α : Type} [Fintype ι] [Fintype α]

noncomputable def gram (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) := U * K * Uᴴ

/-- The formula below needs no inverse of K. -/
noncomputable def deflate [DecidableEq ι] (K : Matrix ι ι ℂ)
    (U : Matrix α ι ℂ) (J : Matrix α α ℂ) :=
  (1 : Matrix ι ι ℂ) - K * Uᴴ * J * U

noncomputable def conditioned [DecidableEq ι] (K : Matrix ι ι ℂ)
    (U : Matrix α ι ℂ) (J : Matrix α α ℂ) :=
  deflate K U J * K

variable (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (J : Matrix α α ℂ)

theorem apply_mirror {n : Type} (A : Matrix n ι ℂ) (c : ℂ)
    (hm : K + Kᴴ = c • (K * Kᴴ)) :
    A * K * Aᴴ + (A * K * Aᴴ)ᴴ = c • ((A*K) * (A*K)ᴴ) := by
  have h := congrArg (fun X => A * X * Aᴴ) hm
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] using h

/-- A row combination killing the retained Gram kills all appended
columns on the positive sea, not only the retained columns. -/
theorem singular_rows {n : Type} (W : Matrix n α ℂ)
    (hw : W * gram K U = 0) {c : ℂ}
    (hc : c ≠ 0) (hm : K + Kᴴ = c • (K * Kᴴ)) :
    W * U * K = 0 := by
  have hz : (W*U)*K*(W*U)ᴴ = 0 := by
    have h := congrArg (fun X => X * Wᴴ) hw
    simpa only [gram, Matrix.conjTranspose_mul, Matrix.zero_mul, Matrix.mul_assoc] using h
  have h := apply_mirror K (W*U) c hm
  rw [hz, Matrix.conjTranspose_zero, add_zero] at h
  exact Matrix.self_mul_conjTranspose_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_left hc)

variable [DecidableEq ι]

theorem condition_formula :
    conditioned K U J = K - K * Uᴴ * J * U * K := by
  rw [conditioned, deflate, Matrix.sub_mul, Matrix.one_mul]

theorem change_rank :
    (K - conditioned K U J).rank ≤ Fintype.card α := by
  rw [condition_formula, sub_sub_cancel]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))

variable [DecidableEq α]

theorem conditional_left (h : gram K U * J = 1) :
    U * conditioned K U J = 0 := by
  rw [condition_formula, Matrix.mul_sub, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U,
    ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, ← gram, h, Matrix.one_mul, sub_self]

theorem conditional_right (h : J * gram K U = 1) :
    conditioned K U J * Uᴴ = 0 := by
  rw [condition_formula, Matrix.sub_mul]
  have he := congrArg (fun X => K * Uᴴ * X) h
  simp only [gram, Matrix.mul_one, Matrix.mul_assoc] at he
  simp only [Matrix.mul_assoc, he, sub_self]

theorem conditional_mirror (h : J * gram K U = 1) {c : ℂ}
    (hm : K + Kᴴ = c • (K * Kᴴ)) :
    conditioned K U J + (conditioned K U J)ᴴ =
      c • (conditioned K U J * (conditioned K U J)ᴴ) := by
  have he : conditioned K U J * (deflate K U J)ᴴ = conditioned K U J := by
    rw [deflate, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      conditional_right K U J h, Matrix.zero_mul, sub_zero]
  have hh := apply_mirror K (deflate K U J) c hm
  rw [← conditioned, he] at hh
  exact hh

end VacuumRank

#print axioms VacuumRank.gram
#print axioms VacuumRank.deflate
#print axioms VacuumRank.conditioned
#print axioms VacuumRank.apply_mirror
#print axioms VacuumRank.singular_rows
#print axioms VacuumRank.condition_formula
#print axioms VacuumRank.change_rank
#print axioms VacuumRank.conditional_left
#print axioms VacuumRank.conditional_right
#print axioms VacuumRank.conditional_mirror
