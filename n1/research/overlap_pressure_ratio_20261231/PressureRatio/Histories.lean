import PressureRatio.Absorb

/-! The clipping estimate survives a vanishing additive error at each step. As in SlopeSelection.Tail the horizon is fixed before the cutoff thresholds. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open SlopeSelection

namespace PressureRatio

variable {w : Window} {Y : ℕ → ℕ → Sample w} {d K : ℕ}

def Fading (Y : ℕ → ℕ → Sample w) (d K : ℕ) : Prop :=
  ∀ δ > 0, ∀ᶠ i in atTop, ∀ N, Step (Y i (N+K)) (Y (i+d) N) δ

theorem tail_histories (s : Fading Y d K) (small : Vanishes (Bad Y))
    (W : ℝ) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, Nonempty (History (Y i N) W ε n) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨initial _ _ he⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := eventually_atTop.mp ((ih.and (eventually_cheap small W (half_pos he))).and (s (ε/2) (half_pos he)))
    refine eventually_atTop.mpr ⟨i+d, ?_⟩
    intro j hj
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ j by omega)
    obtain ⟨⟨a,b⟩,c⟩ := hi u (by omega)
    filter_upwards [(tendsto_add_atTop_nat K).eventually (a.and b)] with N hN
    obtain ⟨⟨H⟩, cheap⟩ := hN
    exact absorb H (c N) cheap

theorem passage (s : Fading Y d K) (small : Vanishes (Bad Y)) :
    Vanishes (fun i N => good w (Y i N).g) := by
  intro ε he
  have hd : 0 < ε/3 := by positivity
  obtain ⟨n, hn⟩ := ((shrink w).eventually (gt_mem_nhds hd)).exists
  filter_upwards [tail_histories s small (threshold w n) hd n,
    eventually_cheap small (threshold w n) hd] with i h b
  filter_upwards [h,b] with N hN bN
  obtain ⟨j⟩ := hN
  exact (good_bound bN j).trans (by linarith)

end PressureRatio

#print axioms PressureRatio.tail_histories
#print axioms PressureRatio.passage
