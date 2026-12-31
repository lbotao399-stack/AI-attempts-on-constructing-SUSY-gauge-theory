import TargetReconstruction.Energy.Slope.Tail

/-!
# The clipped integrals for a sequence of schedules

`Slope/Tail.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra) with one more index `l`, the schedule. A step goes from the period `i + d` of the schedule `l` to the period `i` of the schedule `l + 1`, and is asked for late cutoffs only.
The smallness is asked for each schedule separately: a comparison with `n` steps from the schedule `l` reads only `l, ..., l + n`, and `n` is chosen before the period.
-/

noncomputable section
open Filter Topology Set MeasureTheory

namespace SlopeSelection

variable {w : Window} {Y : ℕ → ℕ → ℕ → Sample w} {d K : ℕ}

/-- One step, for late cutoffs. How late may depend on the schedule and on the period. -/
def LateChain (Y : ℕ → ℕ → ℕ → Sample w) (d K : ℕ) : Prop :=
  ∀ l i, ∀ᶠ N in atTop, Moves (Y (l + 1) i (N + K)) (Y l (i + d) N)

theorem late_history_family (s : LateChain Y d K) (small : ∀ l, Vanishes (Bad (Y l))) (W : ℝ) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    ∀ l, ∀ᶠ i in atTop, ∀ᶠ N in atTop, Nonempty (History (Y l i N) W ε n) := by
  induction n with
  | zero => exact fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨initial _ _ he⟩
  | succ n ih =>
    intro l
    obtain ⟨i, hi⟩ := eventually_atTop.mp ((ih (l + 1)).and (eventually_cheap (small (l + 1)) W he))
    refine eventually_atTop.mpr ⟨i + d, fun j hj => ?_⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ j by omega)
    obtain ⟨a, b⟩ := hi u (by omega)
    filter_upwards [(tendsto_add_atTop_nat K).eventually (a.and b), s l u] with N hN step
    obtain ⟨⟨H⟩, cheap⟩ := hN
    exact extend_history H step cheap

/-- **The clipped integrals tend to zero in each schedule.** -/
theorem clipped_vanishes_family (s : LateChain Y d K) (small : ∀ l, Vanishes (Bad (Y l))) (l : ℕ) :
    Vanishes (fun i N => good w (Y l i N).g) := by
  intro ε he
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ := ((shrink w).eventually (gt_mem_nhds hd)).exists
  filter_upwards [late_history_family s small (threshold w n) hd n l, eventually_cheap (small l) (threshold w n) hd] with i h b
  filter_upwards [h, b] with N hN bN
  obtain ⟨j⟩ := hN
  exact (good_bound bN j).trans (by linarith)

end SlopeSelection
