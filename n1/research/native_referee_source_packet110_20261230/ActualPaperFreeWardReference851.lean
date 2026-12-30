import Paper.Step02
import Mathlib.Tactic

noncomputable section
open Complex Matrix
open scoped Matrix

namespace Paper.FreeWardReference851

def p (i : Fin 4) : ℂ := if i=0 then 1 else if i=3 then I else 0
def q (i : Fin 4) : ℂ := if i=0 then -1 else if i=3 then I else 0
def a (i : Fin 4) : ℂ := if i=1 then 1 else 0
def u (i : Fin 4) : ℂ := if i=2 then 1 else if i=3 then -1 else 0
def bilDot (x y : Fin 4 → ℂ) : ℂ := ∑ i, x i * y i
def entry : ℕ → ℕ → ℕ → ℂ
  | 0,0,3 => -I
  | 0,1,2 => -I
  | 0,2,1 => I
  | 0,3,0 => I
  | 1,0,3 => -1
  | 1,1,2 => 1
  | 1,2,1 => 1
  | 1,3,0 => -1
  | 2,0,2 => -I
  | 2,1,3 => I
  | 2,2,0 => I
  | 2,3,1 => -I
  | 3,0,2 => 1
  | 3,1,3 => 1
  | 3,2,0 => 1
  | 3,3,1 => 1
  | _,_,_ => 0

theorem gammaPolar : (gamma 1 *ᵥ u) 0 = 1 := by
  change (∑ j : Fin 4, gamma 1 0 j * u j) = 1
  rw [Fin.sum_univ_four]
  change (0:ℂ)*0 + 0*0 + 0*1 + (-1)*(-1) = 1
  ring

theorem nonzeroCurrentPolar : ((-8:ℂ) • (gamma 1 *ᵥ u)) 0 ≠ 0 := by
  change (-8:ℂ) * (gamma 1 *ᵥ u) 0 ≠ 0
  rw [gammaPolar]
  norm_num

theorem polarizations :
    bilDot p p = 0 ∧ bilDot q q = 0 ∧
    bilDot p a = 0 ∧ bilDot q a = 0 ∧ bilDot p q = -2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold bilDot <;> rw [Fin.sum_univ_four]
  · change (1:ℂ)*1 + 0*0 + 0*0 + I*I = 0
    rw [I_mul_I]; ring
  · change (-1:ℂ)*(-1) + 0*0 + 0*0 + I*I = 0
    rw [I_mul_I]; ring
  · change (1:ℂ)*0 + 0*1 + 0*0 + I*0 = 0
    ring
  · change (-1:ℂ)*0 + 0*1 + 0*0 + I*0 = 0
    ring
  · change (1:ℂ)*(-1) + 0*0 + 0*0 + I*I = -2
    rw [I_mul_I]; ring

theorem gammaDiracPolar : gamma 0 *ᵥ u = I • (gamma 3 *ᵥ u) := by
  funext x
  fin_cases x
  · change (∑ j : Fin 4, gamma 0 0 j * u j) = I * (∑ j : Fin 4, gamma 3 0 j * u j)
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change (0:ℂ)*0 + 0*0 + 0*1 + (-I)*(-1) = I*(0*0+0*0+1*1+0*(-1))
    ring
  · change (∑ j : Fin 4, gamma 0 1 j * u j) = I * (∑ j : Fin 4, gamma 3 1 j * u j)
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change (0:ℂ)*0 + 0*0 + (-I)*1 + 0*(-1) = I*(0*0+0*0+0*1+1*(-1))
    ring
  · change (∑ j : Fin 4, gamma 0 2 j * u j) = I * (∑ j : Fin 4, gamma 3 2 j * u j)
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change (0:ℂ)*0 + I*0 + 0*1 + 0*(-1) = I*(1*0+0*0+0*1+0*(-1))
    ring
  · change (∑ j : Fin 4, gamma 0 3 j * u j) = I * (∑ j : Fin 4, gamma 3 3 j * u j)
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change I*(0:ℂ) + 0*0 + 0*1 + 0*(-1) = I*(0*0+1*0+0*1+0*(-1))
    ring

#print axioms gammaPolar
#print axioms nonzeroCurrentPolar
#print axioms polarizations
#print axioms gammaDiracPolar
end Paper.FreeWardReference851
