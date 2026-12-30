import SpinMove
import UniformForm

/-! Magnetic translations implementing independent discrete phase changes.
The translating unitary is built from the actual four shifts. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def thetaSpinPhases (θ : ℝ) (a b c d : ℕ) : Axis → ℂ :=
  ![(star (thetaQ θ))^a,(thetaQ θ)^b,(star (thetaQ θ))^c,(thetaQ θ)^d]

omit [DecidableEq I] in
theorem theta_reverse (θ : ℝ) {U T : Op I} (h : U * T = thetaQ θ • (T * U)) :
    T * U = star (thetaQ θ) • (U * T) := by rw [h,smul_smul,theta_unit,one_smul]

theorem theta_spin_move (θ : ℝ) (W : WilsonFrame I)
    (h01 : W.T 0 * W.T 1 = thetaQ θ • (W.T 1 * W.T 0))
    (h23 : W.T 2 * W.T 3 = thetaQ θ • (W.T 3 * W.T 2))
    (h02 : W.T 0 * W.T 2 = W.T 2 * W.T 0) (h03 : W.T 0 * W.T 3 = W.T 3 * W.T 0)
    (h12 : W.T 1 * W.T 2 = W.T 2 * W.T 1) (h13 : W.T 1 * W.T 3 = W.T 3 * W.T 1)
    (a b c d : ℕ) :
    ∃ C : Op I, C ∈ unitary (Op I) ∧ Commute C (spinSelector W) ∧
      ∀ i : Axis, C * W.T i = thetaSpinPhases θ a b c d i • (W.T i * C) := by
  refine ⟨W.T 1 ^ a * W.T 0 ^ b * (W.T 3 ^ c * W.T 2 ^ d),?_,?_,?_⟩
  · exact mul_mem (mul_mem (pow_mem (W.shiftU 1) a) (pow_mem (W.shiftU 0) b))
      (mul_mem (pow_mem (W.shiftU 3) c) (pow_mem (W.shiftU 2) d))
  · exact ((move_spin W 1).pow_left a |>.mul_left ((move_spin W 0).pow_left b)).mul_left
      ((move_spin W 3).pow_left c |>.mul_left ((move_spin W 2).pow_left d))
  intro i
  fin_cases i
  · simpa only [one_pow,one_mul,mul_one] using! move_mul
      (move_mul (move_pow (theta_reverse θ h01) a) (move_pow (move_trivial (U:=W.T 0) rfl) b))
      (move_mul (move_pow (move_trivial h03.symm) c) (move_pow (move_trivial h02.symm) d))
  · simpa only [one_pow,one_mul,mul_one] using! move_mul
      (move_mul (move_pow (move_trivial (U:=W.T 1) rfl) a) (move_pow h01 b))
      (move_mul (move_pow (move_trivial h13.symm) c) (move_pow (move_trivial h12.symm) d))
  · simpa only [one_pow,one_mul,mul_one] using! move_mul
      (move_mul (move_pow (move_trivial h12) a) (move_pow (move_trivial h02) b))
      (move_mul (move_pow (theta_reverse θ h23) c) (move_pow (move_trivial (U:=W.T 2) rfl) d))
  · simpa only [one_pow,one_mul,mul_one] using! move_mul
      (move_mul (move_pow (move_trivial h13) a) (move_pow (move_trivial h03) b))
      (move_mul (move_pow (move_trivial (U:=W.T 3) rfl) c) (move_pow h23 d))

#print axioms theta_reverse
#print axioms theta_spin_move
end Actual1655.EvenFlux
