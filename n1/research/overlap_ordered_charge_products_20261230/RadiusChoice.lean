import RadiusOrder
import RadiusCost

/-!
# The separated schedule and arbitrary permutations of the moving slots
-/
noncomputable section
open Filter
open scoped Filter
namespace LocalCharge

structure Schedule (p : ℝ) (R : ℕ → ℝ) : Prop where
  exponent : 2 ≤ p
  start : 3 ≤ R 0
  next : ∀ n, Real.exp (R n ^ (2*p)) ≤ R (n+1)

variable {p : ℝ} {R : ℕ → ℝ}

theorem Schedule.lower (w : Schedule p R) (n : ℕ) : 3 + (n:ℝ) ≤ R n := by
  induction n with
  | zero => simpa using w.start
  | succ n ih =>
    have hp := w.exponent
    have b := Real.self_le_rpow_of_one_le (show 1 ≤ R n by linarith)
      (show 1 ≤ 2*p by linarith)
    have z := (Real.add_one_le_exp (R n ^ (2*p))).trans (w.next n)
    push_cast; linarith

theorem Schedule.one (w : Schedule p R) (n : ℕ) : 1 ≤ R n := by linarith [w.lower n]

theorem Schedule.mono (w : Schedule p R) : Monotone R := by
  apply monotone_nat_of_le_succ
  intro n
  have hp := w.exponent
  have b := Real.self_le_rpow_of_one_le (w.one n) (show 1 ≤ 2*p by linarith)
  linarith [(Real.add_one_le_exp (R n ^ (2*p))).trans (w.next n)]

theorem Schedule.grow (w : Schedule p R) : Tendsto R atTop atTop :=
  tendsto_atTop_mono (fun n => show (n:ℝ) ≤ R n by linarith [w.lower n]) tendsto_natCast_atTop_atTop

theorem Schedule.separate (w : Schedule p R) {i j : ℕ} (less : i < j) :
    Real.exp (R i ^ (2*p)) ≤ R j := (w.next i).trans (w.mono less)

#print axioms LocalCharge.Schedule
#print axioms LocalCharge.Schedule.lower
#print axioms LocalCharge.Schedule.one
#print axioms LocalCharge.Schedule.mono
#print axioms LocalCharge.Schedule.grow
#print axioms LocalCharge.Schedule.separate
end LocalCharge
