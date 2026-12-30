import Recon.Compose.Family

/-! # The node `Positive`: no ratio has a zero, by induction in the volume -/

noncomputable section
open MeasureTheory Filter Set Topology
open LatticeDag.Energy

namespace Recon.Family

/-- The step in the volume is not empty: the volume grows by a factor larger than 1. -/
theorem k_pos {X : Model} (g : X.Good) : 0 < X.k := by
  obtain ⟨Q, hQ, h⟩ := g.volume
  refine Nat.pos_of_ne_zero fun k => ?_
  have := h 0
  rw [k] at this
  nlinarith [g.V 0]

theorem positive : Positive := by
  intro X g c D r d _ L nz i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l
    rcases lt_or_le i X.k with h | h
    · obtain ⟨B, hB⟩ := L.low
      exact fun x hx => (Real.exp_pos _).trans_le (hB i h l x hx)
    · obtain ⟨s, hs, k⟩ := L.step (i - X.k) l
      obtain ⟨x, hx, hn⟩ := ((Icc_infinite g.lt).diff hs).nonempty
      obtain ⟨y, hy, e⟩ := k x hx hn
      rw [Nat.sub_add_cancel h] at e
      exact nz i l ⟨x, inner_sub g hx, by rw [e]; exact (ih _ (Nat.sub_lt (lt_of_lt_of_le (k_pos g) h) (k_pos g)) (l + 1) y hy).ne'⟩

example : Positive := positive

end Recon.Family
#print axioms Recon.Family.positive
