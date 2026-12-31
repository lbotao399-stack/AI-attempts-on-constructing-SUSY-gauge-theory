import ChargedWave.Modes

/-! A lower bound needs only a one-sided estimate on the real skew term. The estimate is simultaneous in both positive inverse weights. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open SparseRunning
namespace ChargedWave

structure Bounds (a : Readings) (b c B : ℝ) : Prop where
  bp : 0 < b
  cp : 0 < c
  cb : c ≤ b
  size : b ≤ B
  plus : b ≤ a.plus.re
  minus : b ≤ a.minus.re
  skew : -2 * (b - c) ≤ a.skew.re
  p : ‖a.plus‖ ≤ B
  m : ‖a.minus‖ ≤ B
  s : ‖a.skew‖ ≤ B

theorem real_evaluation (a : Readings) (x y : ℝ) :
    4 * (evaluate a x y).re = x^2 * a.plus.re + y^2 * a.minus.re + x*y*a.skew.re := by
  simp [evaluate, Complex.div_re, Complex.mul_re, Complex.normSq_apply, pow_two]
  ring

theorem lower {a : Readings} {b c B x y : ℝ} (h : Bounds a b c B)
    (p : 0 ≤ x) (q : 0 ≤ y) :
    c * (x^2 + y^2) ≤ 4 * ‖evaluate a x y‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num : (0:ℝ) ≤ 4))
  rw [real_evaluation]
  have step := mul_nonneg (sub_nonneg.mpr h.cb) (sq_nonneg (x-y))
  linarith only [step, mul_le_mul_of_nonneg_left h.plus (sq_nonneg x),
    mul_le_mul_of_nonneg_left h.minus (sq_nonneg y),
    mul_le_mul_of_nonneg_left h.skew (mul_nonneg p q)]

end ChargedWave

#print axioms ChargedWave.real_evaluation
#print axioms ChargedWave.lower
