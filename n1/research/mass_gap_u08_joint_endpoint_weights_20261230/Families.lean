import Endpoint.Maximum

/-! One divided price per cell sum, with a linear cost for the number of possible unrestricted endpoints. -/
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
variable {r : List α}
variable {G τ κ : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [Fintype τ] [DecidableEq τ] [Fintype κ]
  (g : (Fin r.length → σ) → τ)
  (weights : (Fin r.length → σ) → ℂ)
  (L : (Fin r.length → σ) → F → G)

theorem family (f : κ → α → σ → ℝ)
    (hs : symmetric (fun y => ‖Y y‖))
    (h : ∀ i, available (f i) p b r Y C P V T K J X m d n o u A t c)
    (hm : 0 < m) (hn : 0 < n) (hd : 0 ≤ d) (ho : 0 ≤ o) (hD : 0 ≤ D)
    (hg : ∀ y, ‖weights y‖ ≤ D * ∑ i, weight (f i) r y)
    (hl : ∀ y v, ‖L y v‖ ≤ ‖v‖) :
    m * ((cells r Y g weights L)^2/n) ≤
      2*(rate A t (D * Fintype.card κ) r.length)^2 * (m*n + 2*d*R^2*o) := by
  refine base_price hm hn (cells_nonneg _ _ _ _ _) ?_
    (allowance_square (R:=R) hm hd hn.le ho).le
  refine (sum_bound _ _ _ _ _ f hg hl).trans
    ((mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => charged_arrangement (h i) hs) hD).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,rate,bound,Nat.add_zero]
  ring

#print axioms Endpoint.family

end Endpoint
end
