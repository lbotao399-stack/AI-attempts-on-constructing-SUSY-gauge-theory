import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
open Matrix
open scoped BigOperators
noncomputable section
namespace U08Doubled
abbrev PairIndex (r : ℕ) := Fin r × Fin 2
abbrev QRows (s r : ℕ) := Matrix (PairIndex s) (PairIndex r) ℂ

/-- Literal original U02 pairMatrix with all weights one. -/
def J (r : ℕ) : QRows r r :=
  fun i j => if i.1=j.1 then
    if i.2=0 ∧ j.2=1 then 1 else if i.2=1 ∧ j.2=0 then -1 else 0
    else 0

/-- Actual chiral partner row f' = conjugate f · J, in paired spectral coordinates.
No independence or isometry of the input row list is used. -/
def doubled {s r : ℕ} (F : Matrix (Fin s) (PairIndex r) ℂ) : QRows s r :=
  fun i j => if i.2=0 then F i.1 j
    else if j.2=0 then -star (F i.1 (j.1,1)) else star (F i.1 (j.1,0))

theorem doubled_row_zero {s r : ℕ} (F : Matrix (Fin s) (PairIndex r) ℂ) (i : Fin s) :
    (fun j => doubled F (i,0) j) = F i := by
  funext j
  simp [doubled]

theorem doubled_row_partner {s r : ℕ} (F : Matrix (Fin s) (PairIndex r) ℂ)
    (i : Fin s) (j : PairIndex r) :
    doubled F (i,1) j = ∑ k, star (F i k) * J r k j := by
  rcases j with ⟨a,b⟩
  fin_cases b <;> simp [doubled,J,Fintype.sum_prod_type]

theorem doubled_relation {s r : ℕ} (F : Matrix (Fin s) (PairIndex r) ℂ) :
    doubled F * J r = J s * (doubled F).map star := by
  ext ⟨a,b⟩ ⟨i,j⟩
  fin_cases b <;> fin_cases j <;>
    simp [doubled,J,Matrix.mul_apply,Fintype.sum_prod_type]

theorem J_adjoint (r : ℕ) : (J r)ᴴ = -(J r) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : i=j
  · subst j
    fin_cases b <;> fin_cases c <;> simp [J,Matrix.conjTranspose_apply]
  · simp [J,Matrix.conjTranspose_apply,h,Ne.symm h]

theorem J_unitary_right (r : ℕ) : J r * (J r)ᴴ = 1 := by
  rw [J_adjoint]
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h:i=j
  · subst j
    fin_cases b <;> fin_cases c <;>
      simp [J,Matrix.mul_apply,Fintype.sum_prod_type]
  · fin_cases b <;> fin_cases c <;>
      simp [J,Matrix.mul_apply,Fintype.sum_prod_type,h]

/-- Exact original U02 qRect relation. -/
theorem doubled_qRect {s r : ℕ} (F : Matrix (Fin s) (PairIndex r) ℂ) :
    J s * (doubled F).map star * (J r)ᴴ = doubled F := by
  rw [← doubled_relation F,Matrix.mul_assoc,J_unitary_right,Matrix.mul_one]

/-- Actual whole paired mode restriction commutes with doubling.
The two physical partner slots are never selected independently here. -/
theorem doubled_restrict {s r k : ℕ} (F : Matrix (Fin s) (PairIndex r) ℂ)
    (e : Fin k ↪ Fin r) :
    (doubled F).submatrix id (fun p : PairIndex k => (e p.1,p.2)) =
      doubled (F.submatrix id (fun p : PairIndex k => (e p.1,p.2))) := by
  ext i j
  rfl

#print axioms U08Doubled.doubled_row_zero
#print axioms U08Doubled.doubled_row_partner
#print axioms U08Doubled.doubled_relation
#print axioms U08Doubled.J_adjoint
#print axioms U08Doubled.J_unitary_right
#print axioms U08Doubled.doubled_qRect
#print axioms U08Doubled.doubled_restrict
end U08Doubled
