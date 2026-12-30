import LatticeGap.Nodes
import XuGap.OriginalU05ActualIteratedSelection851

/-! Part of node C1 from upstream's iterated diagonal selection: one choice of periods and cutoffs for
countably many correlation functions. Open for the node: from countably many to all labels and tests. -/

open Filter Topology Set LatticeGap GoT
namespace LatticeMap

/-- Supports one after the other in time have a positive distance in time and lie in one ball. -/
theorem margin {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) :
    ∃ ρ ε : ℝ, 0 < ε ∧ (∀ j, tsupport (f j) ⊆ Metric.closedBall 0 ρ) ∧
      ∀ j j', j < j' → ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j'), x 0 + ε ≤ y 0 := by
  classical
  have hb : ∀ j, ∃ ρ : ℝ, tsupport (f j) ⊆ Metric.closedBall 0 ρ := fun j =>
    (h.1 j).isCompact.isBounded.subset_closedBall 0
  choose ρ hρ using hb
  have he : ∀ q : Fin k × Fin k, ∃ ε : ℝ, 0 < ε ∧ (q.1 < q.2 →
      ∀ x ∈ tsupport (f q.1), ∀ y ∈ tsupport (f q.2), x 0 + ε ≤ y 0) := by
    intro q
    by_cases hq : q.1 < q.2
    · have hc : IsCompact (tsupport (f q.1) ×ˢ tsupport (f q.2)) :=
        (h.1 q.1).isCompact.prod (h.1 q.2).isCompact
      rcases (tsupport (f q.1) ×ˢ tsupport (f q.2)).eq_empty_or_nonempty with h0 | h0
      · refine ⟨1, one_pos, fun _ x hx y hy => ?_⟩
        have : (x, y) ∈ tsupport (f q.1) ×ˢ tsupport (f q.2) := ⟨hx, hy⟩
        rw [h0] at this
        exact this.elim
      · have hf : Continuous fun z : E4 × E4 => z.2 0 - z.1 0 := by fun_prop
        obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn h0 hf.continuousOn
        refine ⟨z.2 0 - z.1 0, sub_pos.2 (h.2 _ _ hq _ hz.1 _ hz.2), fun _ x hx y hy => ?_⟩
        have := hm (show (x, y) ∈ _ from ⟨hx, hy⟩)
        simp only [mem_setOf_eq] at this
        linarith
    · exact ⟨1, one_pos, fun h => (hq h).elim⟩
  choose ε hε hs using he
  obtain ⟨r, hr⟩ := (Set.finite_range ρ).bddAbove
  obtain ⟨δ, hδ, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q, δ ≤ ε q := by
    rcases isEmpty_or_nonempty (Fin k × Fin k) with h0 | h0
    · exact ⟨1, one_pos, fun q => (h0.false q).elim⟩
    · obtain ⟨q, hq⟩ := Finite.exists_min ε
      exact ⟨ε q, hε q, hq⟩
  refine ⟨r, δ, hδ, fun j => (hρ j).trans (Metric.closedBall_subset_closedBall (hr ⟨j, rfl⟩)), ?_⟩
  intro j j' hj x hx y hy
  have := hs (j, j') hj x hx y hy
  linarith [hd (j, j')]

theorem compactness_countable {tr : Trajectory} (R : Renormalization tr) (hB : Bounds R)
    {I : Type*} [Countable I] (k : I → ℕ) (V : ∀ j, Fin (k j) → Label) (f : ∀ j, Fin (k j) → Test)
    (hf : ∀ j, TimeOrdered (f j)) :
    ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) (box : ℕ → I → ℂ) (S : I → ℂ), ∀ j,
      (∀ᶠ i in atTop, Tendsto (fun N => (R.sub p c hp hc).corr i N (V j) (f j)) atTop (𝓝 (box i j))) ∧
      Tendsto (fun i => box i j) atTop (𝓝 (S j)) := by
  classical
  have h1 : ∀ j, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖R.corr i N (V j) (f j)‖ ≤ C := by
    intro j
    obtain ⟨ρ, ε, hε, hr, hs⟩ := margin (hf j)
    obtain ⟨C, s, h⟩ := hB (k j) (V j) ρ ε hε
    exact ⟨_, h.mono fun i hi => hi.mono fun N hN => hN (f j) hr hs⟩
  choose C hC using h1
  let X : ℕ → ℕ → I → ℂ := fun i N j =>
    if ‖R.corr i N (V j) (f j)‖ ≤ C j then R.corr i N (V j) (f j) else 0
  have hX : ∀ i N j, ‖X i N j‖ ≤ max (C j) 0 := by
    intro i N j
    by_cases h : ‖R.corr i N (V j) (f j)‖ ≤ C j
    · simp only [X, if_pos h]
      exact h.trans (le_max_left _ _)
    · simp [X, if_neg h]
  obtain ⟨c, p, Y, v, hc, hp, hY, hv, -, -⟩ :=
    XuGap.NativeSchwartz.originalU05ActualIteratedSelection851 X 0 (fun _ _ j => max (C j) 0)
      (fun d n l j => hX d _ j) id strictMono_id (fun j => max (C j) 0)
      (fun s Y _ h d j => le_of_tendsto (h (id d) 0 j).norm (Eventually.of_forall fun n => hX _ _ j))
  refine ⟨p, c, hp, hc, fun i j => Y (p i) 0 j, v, fun j => ⟨?_, hv j⟩⟩
  filter_upwards [hp.tendsto_atTop.eventually (hC j)] with i hi
  have h := hY (p i) 0 j
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h
  refine h.congr' ((hc.tendsto_atTop.eventually hi).mono fun N hN => ?_)
  exact if_pos hN

end LatticeMap
