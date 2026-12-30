import Endpoint.Exchange
import Endpoint.Divided

/-! A common one-endpoint bound survives every choice of free coordinate. -/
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
variable {r : List α}

def allowance (m d R n o : ℝ) := Real.sqrt (2*d*R^2*n*o/m)

theorem allowance_square (hm : 0 < m) (hd : 0 ≤ d) (hn : 0 ≤ n) (ho : 0 ≤ o) :
    m * (allowance m d R n o)^2 = 2*d*R^2*n*o := by
  rw [allowance,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hm.ne']

include Q in
theorem Input.exchanged (hl : r.Perm (l ++ [z])) (hs : symmetric (fun t => ‖Y t‖)) :
    value w Y r ≤ bound A t (n + allowance m d R n o) 0 r.length := by
  have hh : value w Y [z] ≤ allowance m d R n o := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    apply le_of_mul_le_mul_left _ Q.mass
    exact Q.endpoint.trans_eq (allowance_square (R:=R) Q.mass Q.dim Q.norm.le Q.odd).symm
  rw [value_perm hl hs,hl.length_eq,List.length_append,List.length_singleton]
  unfold bound
  have a := zero_le_one.trans Q.growth
  have b := Q.scale
  exact Q.recurrence.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by positivity))

def available (w : α → σ → ℝ) (p : α → σ → ℝ) (b : α × σ → α × σ → ℂ)
    (r : List α) (Y : List (α × σ) → F) (C : α × σ → F → F)
    (P : α → Frame σ β R) (V : Matrix η ι ℂ) (T : Matrix ι β ℂ)
    (K J : Matrix β β ℂ) (X : Matrix ι β ℂ)
    (m d n o u A t : ℝ) (c : σ → ℝ) :=
  ∃ l z, r.Perm (l ++ [z]) ∧ Nonempty (Input w p b l z Y C P V T K J X m d n o u A t c)

theorem charged_arrangement (h : available w p b r Y C P V T K J X m d n o u A t c)
    (hs : symmetric (fun t => ‖Y t‖)) :
    value w Y r ≤ bound A t (n + allowance m d R n o) 0 r.length := by
  obtain ⟨l,z,hp,⟨H⟩⟩ := h
  exact H.exchanged hp hs

#print axioms Endpoint.allowance
#print axioms Endpoint.allowance_square
#print axioms Endpoint.Input.exchanged
#print axioms Endpoint.available
#print axioms Endpoint.charged_arrangement

end Endpoint
end
