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
