import ChargeLimit.MixingDichotomy

/-! A scalar alternative to selecting a sequence of mixing ratios. It uses only two by two minors of the calibrated responses. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}

def RankAtMostOne (B : TestFamily) (D : Data) : Prop :=
  ∀ p q : Slot B,
    p.read D 1 0 * q.read D 0 1 = q.read D 1 0 * p.read D 0 1

theorem RankAtMostOne.active (h : RankAtMostOne B D) (ha : Active B D) :
    SilentPairs B D 1 (Intrinsic.slope B D) := by
  unfold Active at ha
  intro p
  unfold Intrinsic.slope Intrinsic.quotient
  rw [dif_pos ha,p.linear D 1,one_mul,div_mul_eq_mul_div,
    neg_mul,neg_div,← sub_eq_add_neg,sub_eq_zero,eq_div_iff ha.choose_spec]
  exact h p ha.choose

theorem Silent.rank {z y : ℂ} (h : SilentPairs B D z y) (hne : z ≠ 0 ∨ y ≠ 0) :
    RankAtMostOne B D := by
  intro p q
  have hp := h p
  have hq := h q
  rw [p.linear D z y] at hp
  rw [q.linear D z y] at hq
  rcases hne with hz|hy
  · apply mul_left_cancel₀ hz
    linear_combination q.read D 0 1 * hp - p.read D 0 1 * hq
  apply mul_left_cancel₀ hy
  linear_combination p.read D 1 0 * hq - q.read D 1 0 * hp

theorem minor_criterion (hb : BoundedLimit L) :
    RankAtMostOne B L.table ↔ ∃ z y : ℂ, (z ≠ 0 ∨ y ≠ 0) ∧ Quiet B L z y := by
  constructor
  · intro h
    by_cases ha : Active B L.table
    · exact ⟨1,_,Or.inl one_ne_zero,(Intrinsic.bounded_iff hb B _ _).mp (h.active ha)⟩
    exact ⟨0,1,Or.inr one_ne_zero,(Intrinsic.bounded_iff hb B _ _).mp (silent_iff.mp ha)⟩
  rintro ⟨z,y,hn,he⟩
  exact Silent.rank ((Intrinsic.bounded_iff hb B _ _).mpr he) hn

end ChargeLimit.Mixing
