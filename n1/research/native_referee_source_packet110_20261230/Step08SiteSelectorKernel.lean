import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
namespace Paper
open Matrix
noncomputable section
namespace SiteSelectorKernel
variable {X S A : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A]

def insert (x : X) (a : A) : Matrix S (X×S×A) ℂ :=
  of fun α p => if p=(x,α,a) then 1 else 0

def spin (T : Matrix S S ℂ) : Matrix (X×S×A) (X×S×A) ℂ :=
  of fun p q => if p.1=q.1 then T p.2.1 q.2.1*(1:Matrix A A ℂ) p.2.2 q.2.2 else 0

theorem row_apply {ι : Type*} (x : X) (a : A)
    (M : Matrix (X×S×A) ι ℂ) (α : S) (p : ι) :
    (insert x a*M : Matrix S ι ℂ) α p=M (x,α,a) p := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (x,α,a)]
  · simp [insert]
  · intro q hq h
    simp [insert,h]
  · simp

theorem insert_spin_right (x : X) (a : A) (T : Matrix S S ℂ) :
    insert x a*spin T=T*insert x a := by
  apply Matrix.ext
  intro α p
  calc
    _ = spin T (x,α,a) p := row_apply x a (spin T) α p
    _ = _ := by
      rw [Matrix.mul_apply]
      rcases p with ⟨y,β,b⟩
      by_cases hx : y=x
      · subst y
        by_cases ha : b=a
        · subst b
          simp [spin,insert,Matrix.one_apply]
        · simp [spin,insert,Matrix.one_apply,ha,Ne.symm ha]
      · simp [spin,insert,Matrix.one_apply,hx,Ne.symm hx]

#print axioms row_apply
#print axioms insert_spin_right
end SiteSelectorKernel
end
end Paper
