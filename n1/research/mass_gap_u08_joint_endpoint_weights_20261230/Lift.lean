import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! Independent height choices at ordered positions. Equal labels or equal readings are never identified. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}

def run (w : α → σ → ℝ) : List α → (List (α × σ) → ℝ) → ℝ
  | [], f => f []
  | a :: l, f => ∑ i, w a i * run w l (fun r => f ((a,i)::r))

theorem run_mono (hw : ∀ a i, 0 ≤ w a i) (l : List α)
    {f g : List (α × σ) → ℝ} (h : ∀ r, f r ≤ g r) :
    run w l f ≤ run w l g := by
  induction l generalizing f g with
  | nil => exact h []
  | cons a l ih =>
    simp only [run]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih fun _ => h _) (hw a i)

theorem run_pos (hw : ∀ a i, 0 ≤ w a i) (l : List α)
    {f : List (α × σ) → ℝ} (h : ∀ r, 0 ≤ f r) : 0 ≤ run w l f := by
  induction l generalizing f with
  | nil => exact h []
  | cons a l ih =>
    rw [run]
    exact sum_nonneg fun i _ => mul_nonneg (hw a i) (ih fun _ => h _)

theorem run_add (l : List α) (f g : List (α × σ) → ℝ) :
    run w l (fun r => f r + g r) = run w l f + run w l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    simp only [run,ih,mul_add,sum_add_distrib]

theorem run_scalar (l : List α) (c : ℝ) (f : List (α × σ) → ℝ) :
    run w l (fun r => c * f r) = c * run w l f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [run,run,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ih,mul_left_comm]

theorem run_const_zero (l : List α) :
    run w l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [run,ih]

#print axioms Endpoint.run
#print axioms Endpoint.run_mono
#print axioms Endpoint.run_pos
#print axioms Endpoint.run_add
#print axioms Endpoint.run_scalar
#print axioms Endpoint.run_const_zero

end Endpoint
end
