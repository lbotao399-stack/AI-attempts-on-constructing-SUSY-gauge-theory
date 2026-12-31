import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite spin and scalar reductions, not a formalized physical RP theorem.
The exterior algebra, gauge Haar and finite chessboard binding are analytic. -/
namespace FineCurvatureChessboard
open Matrix Complex
abbrev SMat := Matrix (Fin 4) (Fin 4) ℂ

def C : SMat := fun i j => if i=0 ∧ j=3 ∨ i=2 ∧ j=1 then 1 else if i=1 ∧ j=2 ∨ i=3 ∧ j=0 then -1 else 0
def g0 : SMat := fun i j => if i=j then if i=0 ∨ i=1 then 1 else -1 else 0
def g1 : SMat := fun i j => if i=0 ∧ j=3 ∨ i=1 ∧ j=2 then I else if i=2 ∧ j=1 ∨ i=3 ∧ j=0 then -I else 0
def g2 : SMat := fun i j => if i=0 ∧ j=3 ∨ i=3 ∧ j=0 then 1 else if i=1 ∧ j=2 ∨ i=2 ∧ j=1 then -1 else 0
def g3 : SMat := fun i j => if i=0 ∧ j=2 ∨ i=3 ∧ j=1 then I else if i=1 ∧ j=3 ∨ i=2 ∧ j=0 then -I else 0
def g (n : Fin 4) : SMat := if n=0 then g0 else if n=1 then g1 else if n=2 then g2 else g3
def R (n : Fin 4) : SMat := -(C*g n)
def Pp (n : Fin 4) : SMat := 1+g n
def Pm (n : Fin 4) : SMat := 1-g n
-- Pp and Pm are doubled projectors; the cross identities are homogeneous.

def bar (A : SMat) : SMat := fun i j => star (A i j)

set_option maxHeartbeats 0 in
theorem literal_R_symmetric (n : Fin 4) : (R n)ᵀ = R n := by
  fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [R,g,C,g0,g1,g2,g3,Matrix.mul_apply,Fin.sum_univ_four]

set_option maxHeartbeats 0 in
theorem literal_R_bar_inverse (n : Fin 4) : R n * bar (R n) = 1 := by
  fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [R,bar,g,C,g0,g1,g2,g3,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,
      Complex.I_mul_I]

set_option maxHeartbeats 0 in
theorem literal_cross_minus (n : Fin 4) : (R n)ᵀ * Pm n = - (C * Pp n)ᵀ := by
  fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [R,Pm,Pp,g,C,g0,g1,g2,g3,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,
      Complex.I_mul_I]

set_option maxHeartbeats 0 in
theorem literal_cross_plus (n : Fin 4) : (R n)ᵀ * Pp n = (C * Pm n)ᵀ := by
  fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [R,Pm,Pp,g,C,g0,g1,g2,g3,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,
      Complex.I_mul_I]

set_option maxHeartbeats 0 in
theorem literal_C_reflect (n : Fin 4) : -(R n)ᵀ * bar C * R n = C := by
  fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [R,bar,g,C,g0,g1,g2,g3,Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I]

set_option maxHeartbeats 0 in
theorem literal_gamma_reflect (n j : Fin 4) : -(R n)ᵀ * bar (C*g j) * R n =
    if n=j then -(C*g j) else C*g j := by
  fin_cases n <;> fin_cases j <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [R,bar,g,C,g0,g1,g2,g3,Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I]

set_option maxHeartbeats 0 in
theorem literal_projectors (n : Fin 4) :
    Pp n * Pp n = Pp n + Pp n ∧ Pm n * Pm n = Pm n + Pm n := by
  constructor <;> fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Pp,Pm,g,g0,g1,g2,g3,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,Complex.I_mul_I]

/-- A pointwise body comparison gives the exponential factor twice
when the true normalization is also compared. -/
theorem normalized_body_transfer (a b z w C : ℝ) (hw : 0 < w)
    (hz : 0 < z) (ha : a ≤ Real.exp C*b) (hb : 0 ≤ b)
    (hzw : Real.exp (-C)*w ≤ z) : a/z ≤ Real.exp (2*C)*(b/w) := by
  have h := mul_pos (Real.exp_pos (-C)) hw
  calc
    _ ≤ (Real.exp C*b)/(Real.exp (-C)*w) := by
      apply (div_le_div_iff₀ hz h).2
      exact (mul_le_mul_of_nonneg_right ha h.le).trans (mul_le_mul_of_nonneg_left hzw (mul_nonneg (Real.exp_pos C).le hb))
    _ = _ := by
      rw [Real.exp_neg, show 2*C = C+C by ring, Real.exp_add]
      field_simp [ne_of_gt hw, ne_of_gt (Real.exp_pos C)]

/-- Pay uniform spin comparison cost once using k≥1. -/
theorem pay_spin_prefactor (k : ℕ) (cost gap : ℝ)
    (hk : 1 ≤ k) (hg : 0 ≤ gap) (hc : cost ≤ gap) :
    cost-2*gap*(k:ℝ) ≤ -gap*(k:ℝ) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_left hk' hg
  linarith

theorem board_budget (β s ent : ℝ) (h : ent ≤ β*s^2/8) :
    -β*s^2/4+ent ≤ -β*s^2/8 := by linarith

/-- Max-wall contradiction with one unequal cut edge removed. -/
theorem duplicate_walls (a b old cut : ℕ) (hc : 0 < cut)
    (he : a+b+2*cut = 2*old) : a < old ∨ b < old := by omega

#print axioms literal_R_symmetric
#print axioms literal_R_bar_inverse
#print axioms literal_cross_minus
#print axioms literal_cross_plus
#print axioms literal_C_reflect
#print axioms literal_gamma_reflect
#print axioms literal_projectors
#print axioms normalized_body_transfer
#print axioms pay_spin_prefactor
#print axioms board_budget
#print axioms duplicate_walls
end FineCurvatureChessboard
