import ChargeLimit.MixingColumns
import ChargeLimit.MixingEscape

/-! All possible finite test outcomes, including vanishing of either or both limiting columns. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}

variable {S T : Table B}

lemma silent_iff : ¬ Active B D ↔ SilentPairs B D 0 1 := by
  simp only [Active,SilentPairs,not_exists,not_not]

theorem Columns.escape (h : Columns D S T) (hs : SilentPairs B D 0 1)
    (hr : Tendsto (fun n => size (r n)) atTop atTop) : Passes S T r := by
  intro p
  have ht := h.second p
  rw [hs p] at ht
  exact (silent_second ht).mpr ((h.first p).norm.div_atTop hr)

theorem Columns.inactive (h : Columns D S T) (hs : SilentPairs B D 0 1) :
    Passes S T r ↔ SilentPairs B D 1 0 ∨ Tendsto (fun n => size (r n)) atTop atTop := by
  constructor
  · intro hr
    by_cases he : SilentPairs B D 1 0
    · exact Or.inl he
    obtain ⟨p,hp⟩ := not_forall.mp he
    have ht := h.second p
    rw [hs p] at ht
    exact Or.inr ((escape_iff (h.first p) hp ht).mp (hr p))
  rintro (he | he)
  · intro p
    have ht := h.second p
    have hu := h.first p
    rw [hs p] at ht
    rw [he p] at hu
    rw [silent_second ht]
    have hw := hu.norm
    rw [norm_zero] at hw
    exact squeeze_zero (fun _ => div_nonneg (norm_nonneg _) (positive _).le)
      (fun _ => div_le_self (norm_nonneg _) (one _)) hw
  exact h.escape hs he

theorem Columns.quiet (h : Columns L.table S T) (hb : BoundedLimit L) (hr : Passes S T r) :
    (Active B L.table ∧ Tendsto r atTop (𝓝 (slope B L.table)) ∧
      Quiet B L 1 (slope B L.table)) ∨
    (Quiet B L 0 1 ∧ (Quiet B L 1 0 ∨ Tendsto (fun n => size (r n)) atTop atTop)) := by
  by_cases ha : Active B L.table
  · obtain ⟨ht,hs⟩ := (h.active ha).mp hr
    exact Or.inl ⟨ha,ht,(Intrinsic.bounded_iff hb B _ _).mp hs⟩
  have hs := silent_iff.mp ha
  exact Or.inr ⟨(Intrinsic.bounded_iff hb B _ _).mp hs,
    ((h.inactive hs).mp hr).imp_left (Intrinsic.bounded_iff hb B _ _).mp⟩

end ChargeLimit.Mixing
