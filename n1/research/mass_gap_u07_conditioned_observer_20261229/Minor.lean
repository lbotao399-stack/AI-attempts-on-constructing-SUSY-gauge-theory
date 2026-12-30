import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Two values of the actual signed pair polynomial give the trace. No sign is taken after squaring. -/
noncomputable section
namespace PairObserver
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
variable {α : Type} [Fintype α] [DecidableEq α]


theorem at_signs (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 + X).det - (1 - X).det = 2 * trace X := by
  simp only [det_fin_two, add_apply, sub_apply, one_apply, trace, diag_apply,
    Fin.sum_univ_two]
  norm_num
  ring

theorem insert (p q : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hp : 0 < p)
    (a : (p:ℂ)^2 * (1 + X).det = ((p:ℂ) + q)^2)
    (b : (p:ℂ)^2 * (1 - X).det = ((p:ℂ) - q)^2) :
    p * (trace X).re = 2 * q := by
  have h : (p:ℂ) * trace X = 2 * (q:ℂ) := by
    apply mul_left_cancel₀ (show 2 * (p:ℂ) ≠ 0 from mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'))
    linear_combination a - b - (p:ℂ)^2 * at_signs X
  simpa using congrArg Complex.re h

theorem jacobi (G J : Matrix α α ℂ) (V : Matrix α (Fin 2) ℂ)
    (h : G * J = 1) :
    (G + V * Vᴴ).det = G.det * (1 + Vᴴ * J * V).det ∧
    (G - V * Vᴴ).det = G.det * (1 - Vᴴ * J * V).det := by
  have a : G * (1 + J * V * Vᴴ) = G + V * Vᴴ := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      h, Matrix.one_mul]
  have b : G * (1 - J * V * Vᴴ) = G - V * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      h, Matrix.one_mul]
  rw [← a, ← b, det_mul, det_mul, det_one_add_mul_comm,
    det_one_sub_mul_comm, Matrix.mul_assoc]
  trivial

theorem erase (G J : Matrix α α ℂ) (V : Matrix α (Fin 2) ℂ)
    (h : G * J = 1) (p d : ℝ) (hp : 0 < p) (d₀ : G.det = (p:ℂ)^2)
    (a : (G + V * Vᴴ).det = ((p:ℂ) + d)^2)
    (b : (G - V * Vᴴ).det = ((p:ℂ) - d)^2) :
    p * (trace (Vᴴ * J * V)).re = 2 * d := by
  obtain ⟨u,v⟩ := jacobi G J V h
  rw [u, d₀] at a
  rw [v, d₀] at b
  exact insert p d _ hp a b

#print axioms PairObserver.at_signs
#print axioms PairObserver.insert
#print axioms PairObserver.jacobi
#print axioms PairObserver.erase

end PairObserver
end
