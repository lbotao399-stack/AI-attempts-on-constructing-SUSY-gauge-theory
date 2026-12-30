Strict pinned Lean 4.32 trust zero warningsAsError exit 0: arbitrary AP scalar central factor on ordered complex matrix word and exact four-axis product. Actual native `Paper.GluinoGap` path identification separate; huge trust-zero import runs reached first diagnostics then timed out. No native frame theorem asserted. Exact source and receipt:
1fee74b0fbd8d9eccc324b3a5d5b5f893d2cbec03f7b4c2b460e4fdd73625e17  t06-uv20/donor/Step08APWord.lean
4122c19603a491154a5103da69d65dc452010985be276b893dee860bb4324817  t06-uv20/donor/Step08APWord.olean
4f4e51375fa946b68092ba1c78fcc702cb2874a64128410624748c2c5688b04f  t06-uv20/donor/step08-ap-word-replay.log
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
namespace Paper
open Matrix
open scoped BigOperators
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Axis-only AP signs multiply on a finite oriented cell path, independently
of the matrix factors. This does not assume the seam avoids the cell. -/
theorem ap_word_mul (s : List ℝ) (m : List (Matrix n n ℂ))
    (h : s.length = m.length) :
    (List.zipWith (fun a b => a • b) s m).prod = s.prod • m.prod := by
  induction s generalizing m with
  | nil =>
    have hm : m=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    simp [hm]
  | cons a s ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, List.prod_cons, ih m h, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul] ; congr 1 ; ring

omit [DecidableEq n] in
/-- A four-axis corner path with axis signs depending only on its own coordinate. -/
theorem ap_four_axis_frame (s : Fin 4 → ℝ) (m : Fin 4 → Matrix n n ℂ) :
    ((s 0 • m 0)*(s 1 • m 1)*(s 2 • m 2)*(s 3 • m 3)) =
      (∏ i, s i) • (m 0*m 1*m 2*m 3) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  congr 1
  change _ = s 0*(s 1*(s 2*s 3))
  ring

#print axioms ap_word_mul
#print axioms ap_four_axis_frame
end
end Paper
'Paper.ap_word_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.ap_four_axis_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
