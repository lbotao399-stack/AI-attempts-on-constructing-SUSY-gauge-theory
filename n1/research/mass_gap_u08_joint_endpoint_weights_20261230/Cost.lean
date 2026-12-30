import Endpoint.Families

/-! Two ways of pricing a product of endpoint weights. Only the choice with a free slot uses the odd column. -/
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
variable {κ : Type} [Fintype κ] {W : ℝ}

def covers (w : α → σ → ℝ) (Y : List (α × σ) → F)
    (r : List α) (m d R n o W : ℝ) :=
  value w Y r ≤ W * (n + allowance m d R n o)

theorem cost_free (h : available w p b r Y C P V T K J X m d n o u A t c)
    (hs : symmetric (fun y => ‖Y y‖)) (hw : rate A t 1 r.length ≤ W)
    (hn : 0 < n) : covers w Y r m d R n o W := by
  have hh := charged_arrangement h hs
  rw [rate,one_mul] at hw
  rw [bound,Nat.add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hw
    (add_nonneg hn.le (Real.sqrt_nonneg _)))

theorem cost_full (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (hl : ∀ i ∈ r, charged w p b (A*t) i)
    (hn : ‖Y []‖ = n)
    (hW : (r.length.factorial:ℝ)*A^r.length*t^((r.length+1)/2) ≤ W) :
    covers w Y r m d R n o W := by
  have h₀ := zero_le_one.trans ha
  have h₁ : 0 ≤ W := le_trans (by positivity) hW
  refine (all_slots ha ht hs hw h hc r hl).trans ?_
  rw [bound]
  refine mul_le_mul hW ?_ (norm_nonneg _) h₁
  rw [hn]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

omit [NormedSpace ℂ F] in
theorem cover_sum (f : κ → α → σ → ℝ)
    (h : ∀ i, covers (f i) Y r m d R n o W) :
    ∑ i, value (f i) Y r ≤ (Fintype.card κ : ℝ)*W * (n + allowance m d R n o) := by
  unfold covers at h
  exact (sum_le_sum fun i _ => h i).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc])

#print axioms Endpoint.covers
#print axioms Endpoint.cost_free
#print axioms Endpoint.cost_full
#print axioms Endpoint.cover_sum

end Endpoint
end
