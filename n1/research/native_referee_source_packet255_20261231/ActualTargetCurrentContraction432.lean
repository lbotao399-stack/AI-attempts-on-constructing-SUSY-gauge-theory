import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
noncomputable section
namespace ActualTargetCurrentContraction
open Complex Matrix
open scoped BigOperators Matrix ComplexConjugate
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
def eps : Mat2 := !![0,1;-1,0]
def t (l : Fin 4) : Mat2 :=
  ![!![-I,0;0,I],!![-1,0;0,-1],!![0,I;I,0],!![0,-1;1,0]] l
def sig (l : Fin 4) : Mat2 :=
  ![!![0,1;1,0],!![0,-I;I,0],!![1,0;0,-1],!![1,0;0,1]] l
def w : Fin 4 → ℂ := ![-I,-I,-I,1]
def e : Fin 4 → ℂ := ![1,1,1,-1]

theorem eps_t (l : Fin 4) (α β : Fin 2) :
    (∑ γ : Fin 2, eps β γ * t l γ α) = -e l * w l * sig l α β := by
  fin_cases l <;> fin_cases α <;> fin_cases β <;>
    norm_num [eps,t,sig,w,e,Fin.sum_univ_two,Complex.I_mul_I]

theorem contraction (ν l : Fin 4) :
    (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
        sig ν β α * eps β γ * t l γ α) =
      if ν=l then -2 * e l * w l else 0 := by
  fin_cases ν <;> fin_cases l <;>
    norm_num [eps,t,sig,w,e,Fin.sum_univ_two,Complex.I_mul_I] <;> ring

theorem reflection_w (l : Fin 4) : w l / conj (w l) = - e l := by
  fin_cases l <;> norm_num [w,e,Complex.conj_I,Complex.I_mul_I,div_eq_iff]

theorem mixed_normalization (l : Fin 4) (α β : Fin 2) (a c : ℂ) (h : c*c*a=2) :
    -(c*c*a) * (∑ γ : Fin 2, eps β γ * t l γ α) * e l =
      2 * w l * sig l α β := by
  rw [h,eps_t]
  have he : e l * e l = 1 := by fin_cases l <;> norm_num [e]
  calc
    -2 * (-e l * w l * sig l α β) * e l =
      2 * (e l * e l) * w l * sig l α β := by ring
    _ = _ := by rw [he]; ring
end ActualTargetCurrentContraction
#print axioms ActualTargetCurrentContraction.eps_t
#print axioms ActualTargetCurrentContraction.contraction
#print axioms ActualTargetCurrentContraction.reflection_w
#print axioms ActualTargetCurrentContraction.mixed_normalization
