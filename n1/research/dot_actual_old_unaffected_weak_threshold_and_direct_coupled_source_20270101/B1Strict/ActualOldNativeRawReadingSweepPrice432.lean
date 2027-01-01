import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! Exact original ReadingFit.Sweep recurrence, copied alone for native
4.32 verification (do not coimport the defining originals). This prices
the local lower reading fit, not the all-depth field inverse. -/
noncomputable section
open scoped BigOperators
namespace ReadingFit
variable {ι : Type} {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
def sweep (A : Module.End ℂ (∀ i, E i)) : ℕ → Module.End ℂ (∀ i, E i)
  | 0 => 0
  | n+1 => sweep A n + (1 - A.comp (sweep A n))
theorem sweep_next (A : Module.End ℂ (∀ i, E i)) (n : ℕ) (x : ∀ i, E i) :
    sweep A (n+1) x = sweep A n x + (x - A (sweep A n x)) := by
  rw [sweep]
  rfl
def solve (w : ι → ℕ) (A : Module.End ℂ (∀ i, E i)) : Module.End ℂ (∀ i, E i) :=
  LinearMap.pi (fun i => (LinearMap.proj i).comp (sweep A (w i+1)))
end ReadingFit

namespace ActualOldNativeRawReadingSweepPrice432
open ReadingFit
variable {ι : Type} [Fintype ι] {E : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

theorem sweep_price (A : Module.End ℂ (∀ i, E i)) (C : ℝ)
    (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C*‖x‖)
    (x : ∀ i, E i) (n : ℕ) :
    ‖sweep A n x‖ ≤ (2+C)^n * ‖x‖ := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    have hPow : 1 ≤ (2+C)^n :=
      one_le_pow₀ (show 1 ≤ 2+C by linarith)
    have hX := mul_le_mul_of_nonneg_right hPow (norm_nonneg x)
    calc
      _ = ‖sweep A n x + (x - A (sweep A n x))‖ := by rw [sweep_next]
      _ ≤ ‖sweep A n x‖ + ‖x - A (sweep A n x)‖ := norm_add_le _ _
      _ ≤ ‖sweep A n x‖ + (‖x‖ + ‖A (sweep A n x)‖) :=
        add_le_add le_rfl (norm_sub_le _ _)
      _ ≤ ‖sweep A n x‖ + (‖x‖ + C*‖sweep A n x‖) :=
        add_le_add le_rfl (add_le_add le_rfl (hA _))
      _ ≤ (2+C)^n * ‖x‖ + ((2+C)^n*‖x‖ + C*((2+C)^n*‖x‖)) :=
        add_le_add ih (add_le_add (by simpa using hX) (mul_le_mul_of_nonneg_left ih hC))
      _ = (2+C)^(n+1)*‖x‖ := by rw [pow_succ]; ring

theorem solve_price (A : Module.End ℂ (∀ i, E i)) (w : ι → ℕ) (d : ℕ)
    (C : ℝ) (hC : 0≤C) (hA : ∀ x, ‖A x‖ ≤ C*‖x‖)
    (hw : ∀ i, w i≤d) (x : ∀ i, E i) :
    ‖solve w A x‖ ≤ (2+C)^(d+1)*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖sweep A (w i+1) x i‖ ≤ _
  refine (norm_le_pi_norm _ i).trans ((sweep_price A C hC hA x _).trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ (hw i))) (norm_nonneg _)

end ActualOldNativeRawReadingSweepPrice432
#print axioms ActualOldNativeRawReadingSweepPrice432.sweep_price
#print axioms ActualOldNativeRawReadingSweepPrice432.solve_price
