import Endpoint.Joint
import Endpoint.Source

/-! A squared estimate for joint cells on a single physical history. Keep the denominator only once. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : α × σ → α × σ → ℂ}
  {Y : List (α × σ) → F} {a : α} {B : ℝ}
variable {C : α × σ → F → F} {p : α → σ → ℝ}
open Matrix ExteriorRead
variable {ι η β : Type} [Fintype ι] [Fintype η] [Fintype β] [DecidableEq β]
  {R A t m d n o u D : ℝ} {z : α} {c : σ → ℝ} {l : List α}
variable {P : α → Frame σ β R} {V : Matrix η ι ℂ} {T : Matrix ι β ℂ}
  {K J : Matrix β β ℂ} {X : Matrix ι β ℂ}
  (Q : Input w p b l z Y C P V T K J X m d n o u A t c)
variable {G τ : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [Fintype τ] [DecidableEq τ]
  (g : (Fin (l ++ [z]).length → σ) → τ)
  (weights : (Fin (l ++ [z]).length → σ) → ℂ)
  (L : (Fin (l ++ [z]).length → σ) → F → G)

def rate (A t D : ℝ) (k : ℕ) := D * ((k.factorial : ℝ) * A^k * t^(k/2))

include Q

theorem Input.divided (hd : 0 ≤ D)
    (hg : ∀ y, ‖weights y‖ ≤ D * weight w (l ++ [z]) y)
    (hl : ∀ y v, ‖L y v‖ ≤ ‖v‖) :
    m * ((cells (l ++ [z]) Y g weights L)^2/n) ≤
      2*(rate A t D (l.length+1))^2 * (m*n + 2*d*R^2*o) := by
  refine base_price Q.mass Q.norm (cells_nonneg _ _ _ _ _) ?_ Q.endpoint
  refine (group_bound _ _ _ _ _ hg hl).trans
    ((mul_le_mul_of_nonneg_left Q.recurrence hd).trans_eq ?_)
  rw [bound,Nat.add_zero,rate,mul_assoc D]

#print axioms Endpoint.rate
#print axioms Endpoint.Input.divided

end Endpoint
end
