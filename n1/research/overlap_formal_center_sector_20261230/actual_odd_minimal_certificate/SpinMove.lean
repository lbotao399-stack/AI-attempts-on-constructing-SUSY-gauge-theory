import MatchingLines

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

def spinPhases (a b c d : ℕ) : Axis → ℂ :=
  ![(star phaseQ)^a,phaseQ^b,(star phaseQ)^c,phaseQ^d]

omit [DecidableEq I] in
theorem move_mul {U V T : Op I} {q r : ℂ}
    (h : U * T = q • (T * U)) (k : V * T = r • (T * V)) :
    U * V * T = (q*r) • (T * (U*V)) := by
  rw [mul_assoc,k,Matrix.mul_smul,← mul_assoc,h,Matrix.smul_mul,
    smul_smul,mul_comm r,mul_assoc]

theorem move_pow {U T : Op I} {q : ℂ} (h : U * T = q • (T * U)) (a : ℕ) :
    U^a * T = q^a • (T * U^a) := by
  induction a with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ]; exact move_mul ih h

omit [DecidableEq I] in
theorem move_trivial {U T : Op I} (h : U * T = T * U) :
    U * T = (1:ℂ) • (T * U) := by rw [one_smul,h]

omit [DecidableEq I] in
theorem move_reverse {U T : Op I} (h : U * T = phaseQ • (T * U)) :
    T * U = star phaseQ • (U * T) := by rw [h,smul_smul,phase_unit,one_smul]

theorem move_spin (W : WilsonFrame I) (i : Axis) : Commute (W.T i) (spinSelector W) := by
  have hp (j k : Axis) : Commute (W.T i) (planeSelector W j k) :=
    ((Commute.one_right _).add_right
      (((W.spins j i).symm.mul_right (W.spins k i).symm).smul_right Complex.I)).smul_right (1/2:ℝ)
  exact (hp 0 1).add_right (hp 2 3)

theorem spin_move (W : WilsonFrame I)
    (h01 : W.T 0 * W.T 1 = phaseQ • (W.T 1 * W.T 0))
    (h23 : W.T 2 * W.T 3 = phaseQ • (W.T 3 * W.T 2))
    (h02 : W.T 0 * W.T 2 = W.T 2 * W.T 0) (h03 : W.T 0 * W.T 3 = W.T 3 * W.T 0)
    (h12 : W.T 1 * W.T 2 = W.T 2 * W.T 1) (h13 : W.T 1 * W.T 3 = W.T 3 * W.T 1)
    (a b c d : ℕ) :
    ∃ C : Op I, C ∈ unitary (Op I) ∧ Commute C (spinSelector W) ∧
      ∀ i : Axis, C * W.T i = spinPhases a b c d i • (W.T i * C) := by
  refine ⟨W.T 1 ^ a * W.T 0 ^ b * (W.T 3 ^ c * W.T 2 ^ d),?_,?_,?_⟩
  · exact mul_mem (mul_mem (pow_mem (W.shiftU 1) a) (pow_mem (W.shiftU 0) b))
      (mul_mem (pow_mem (W.shiftU 3) c) (pow_mem (W.shiftU 2) d))
  · exact ((move_spin W 1).pow_left a |>.mul_left ((move_spin W 0).pow_left b)).mul_left
      ((move_spin W 3).pow_left c |>.mul_left ((move_spin W 2).pow_left d))
  intro i
  fin_cases i
  · simpa only [one_pow,one_mul,mul_one] using! move_mul
      (move_mul (move_pow (move_reverse h01) a) (move_pow (move_trivial (U:=W.T 0) rfl) b))
      (move_mul (move_pow (move_trivial h03.symm) c) (move_pow (move_trivial h02.symm) d))
  · simpa only [one_pow,one_mul,mul_one] using! move_mul
      (move_mul (move_pow (move_trivial (U:=W.T 1) rfl) a) (move_pow h01 b))
      (move_mul (move_pow (move_trivial h13.symm) c) (move_pow (move_trivial h12.symm) d))
  · simpa only [one_pow,one_mul,mul_one] using! move_mul
      (move_mul (move_pow (move_trivial h12) a) (move_pow (move_trivial h02) b))
      (move_mul (move_pow (move_reverse h23) c) (move_pow (move_trivial (U:=W.T 2) rfl) d))
  · simpa only [one_pow,one_mul,mul_one] using! move_mul
      (move_mul (move_pow (move_trivial h13) a) (move_pow (move_trivial h03) b))
      (move_mul (move_pow (move_trivial (U:=W.T 3) rfl) c) (move_pow h23 d))

theorem oriented_move (m : Matching) (α : Axis → ℝ) {N : Side} (hn : N.val = 20)
    (a b c d : ℕ) :
    let W := oriented N m α
    ∃ C : Op (LineSite N), C ∈ unitary (Op (LineSite N)) ∧ Commute C (spinSelector W) ∧
      ∀ i : Axis, C * W.T i = spinPhases a b c d i • (W.T i * C) := by
  obtain ⟨_,h01,h23,h02,h03,h12,h13⟩ := paired_table m
  exact spin_move (oriented N m α)
    (oriented_pair m α hn 0 1 h01) (oriented_pair m α hn 2 3 h23)
    (oriented_cross m α N 0 2 h02) (oriented_cross m α N 0 3 h03)
    (oriented_cross m α N 1 2 h12) (oriented_cross m α N 1 3 h13) a b c d

#print axioms move_mul
#print axioms move_pow
#print axioms move_trivial
#print axioms move_reverse
#print axioms move_spin
#print axioms spin_move
#print axioms oriented_move
end Actual1655.EvenFlux
