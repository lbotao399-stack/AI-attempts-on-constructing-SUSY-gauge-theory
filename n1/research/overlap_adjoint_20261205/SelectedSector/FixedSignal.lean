import SelectedSector.FiniteMatch

/-! A nonzero chiral pair need not be real. A fixed-margin
modulus test is necessary and sufficient on a converging pair. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f g : D → K → ℂ} {z w : ℂ}

def Signal (p : Filter D) (c : D → Filter K) (f : D → K → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ d in p, ∃ᶠ t in c d, δ ≤ ‖f d t‖

theorem OrderedLimit.signal_iff [p.NeBot] [∀ d, (c d).NeBot] (h : OrderedLimit p c f z) :
    Signal p c f ↔ z ≠ 0 := by
  constructor
  · rintro ⟨δ,hδ,b⟩ rfl
    have k := h.test (u:=fun x => ‖x‖ < δ)
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa only [norm_zero] using hδ)))
    obtain ⟨d,hd,h₀⟩ := (b.and_eventually k).exists
    obtain ⟨t,h₁,h₂⟩ := (hd.and_eventually h₀).exists
    exact not_lt_of_ge h₁ h₂
  · intro hn
    have hp := norm_pos_iff.mpr hn
    have k := h.test (u:=fun x => ‖z‖/2 < ‖x‖)
      (continuous_norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hp)))
    exact ⟨_,half_pos hp,k.frequently.mono fun _ hd =>
      hd.frequently.mono fun _ ht => ht.le⟩

#print axioms XuGap.SelectedSector.Signal
#print axioms XuGap.SelectedSector.OrderedLimit.signal_iff
end XuGap.SelectedSector
