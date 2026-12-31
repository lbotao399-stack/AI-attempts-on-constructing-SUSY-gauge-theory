import MarkedProduct.Long
import MarkedProduct.Power

/-! From the primitive version of (4) and the two evaluations of (13) to a single bound for every truncation. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

structure Reading (H : ℂ) : Prop where
  short : ∃ (n : ℕ) (t : Fin n → ℝ) (u v z : Fin n → ℂ),
    (∑ j, z j) = 1 ∧ ‖H - shortValue n t u v‖ + moment n t u v z ≤ 1/4

theorem read_cap {H : ℂ} (v : Reading H) : ‖H-1‖ ≤ 1/4 := by
  obtain ⟨n,t,u,w,z,h,g⟩ := v.short
  rw [← sub_add_sub_cancel H (shortValue n t u w) 1]
  exact (norm_add_le _ _).trans ((add_le_add le_rfl (short_error h)).trans g)

def Same (v w : ℕ → ℝ) (s N : ℕ) : Prop :=
  ∃ U H : ℂ, Column U s N ∧ Reading H ∧
    (last v s N:ℂ) * U = (last w s N:ℂ) * H

theorem placed {v w : ℕ → ℝ} {s N : ℕ} (p : s ≤ N) (h : Same v w s N) :
    Placement v w s N := by
  obtain ⟨U,H,c,r,e⟩ := h
  exact ⟨U,H,e,column_cap p c,read_cap r⟩

structure Inputs (r : Rates) (v β : ℕ → ℝ) (q N : ℕ) : Prop where
  reach : q ≤ N
  track : Track β r.a r.A r.D q
  tangent : ∃ w x : ℕ → ℝ,
    (∀ j < N, w j ≠ 0) ∧
    LocalData β w x r.L r.κ r.C r.d q ∧ Same v w 0 N ∧ Same v w q N

theorem at_ends {r : Rates} {v β : ℕ → ℝ} {q N : ℕ} (z : Inputs r v β q N) :
    Witness r v β q N := by
  obtain ⟨w,x,p,t,b,u⟩ := z.tangent
  exact ⟨z.track,w,x,⟨z.reach,p,placed (Nat.zero_le _) b,placed z.reach u⟩,t⟩

theorem original_product {r : Rates} {v β : ℕ → ℝ} {q N : ℕ} (z : Inputs r v β q N) :
    r.floor * (len q)^r.low ≤ |first v q| ∧ |first v q| ≤ r.ceiling * (len q)^r.high :=
  actual_power r (at_ends z)

end MarkedProduct

#print axioms MarkedProduct.read_cap
#print axioms MarkedProduct.placed
#print axioms MarkedProduct.at_ends
#print axioms MarkedProduct.original_product
