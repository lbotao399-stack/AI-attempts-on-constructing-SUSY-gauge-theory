import TargetReconstruction.Words.Nodes
import TargetReconstruction.Periodic.PointSupport
import TargetReconstruction.Periodic.WordN
import TargetReconstruction.Periodic.Cell

/-!
# Laws for words with disjoint supports

Compact disjoint supports stay separate on all sufficiently large tori.
This lets us pass linearity and translation to the limit. The cell margins
give disjoint supports, so the periodic cell bound passes to the same limit.
-/

namespace TargetReconstruction.Words
open Filter Paper TargetReconstruction TargetReconstruction.Periodic
open scoped Topology SchwartzMap

variable {V : Type} {w u u' : Word V} {d : ℕ → ℝ}

/-- The finitely many pairs of supports admit a common positive margin. -/
private theorem commonMargin (h : Disjoined w) :
    ∃ δ > 0, w.Pairwise fun e f =>
      ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport f.2, δ ≤ ‖x - y‖ := by
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, w.Pairwise fun e f =>
      ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport f.2, δ ≤ ‖x - y‖ := by
    simp only [List.pairwise_iff_get, eventually_all]
    intro i j hij
    obtain ⟨r, hr, hsep⟩ := (List.pairwise_iff_get.mp h.2 i j hij).exists_thickenings
      (h.1 _ (List.get_mem w i)).isCompact (isClosed_tsupport _)
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ x hx y hy
    rw [← dist_eq_norm]
    exact hδ.2.le.trans (le_of_not_gt fun hxy =>
      Set.disjoint_left.mp hsep (Metric.self_subset_thickening hr _ hx)
        (Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩))
  exact ((eventually_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioi 0).and hm).exists

private theorem eventuallySeparate (hd : Tendsto d atTop atTop) (h : Disjoined w) :
    ∀ᶠ i in atTop, Separate (d i) w := by
  obtain ⟨δ, hδ, hs⟩ := commonMargin h
  have hi : ∀ᶠ i in atTop, ∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ d i / 2 - δ := by
    refine (eventually_all_finite w.finite_toSet).mpr fun e he => ?_
    obtain ⟨C, hC⟩ := (h.1 e he).isCompact.isBounded.exists_norm_le
    filter_upwards [hd.eventually (eventually_ge_atTop (2 * (C + δ)))] with i hi x hx μ
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x μ).trans ((hC x hx).trans (by linarith))
  exact hi.mono fun _ hbox => WordN.sep hδ ⟨hbox, hs⟩

private theorem replaceSlot {v v' : V} {f g l : Test}
    (h : Disjoined (u ++ (v,f) :: u')) (h' : Disjoined (u ++ (v,g) :: u'))
    (hl : tsupport l ⊆ tsupport f ∪ tsupport g) :
    Disjoined (u ++ (v',l) :: u') := by
  simp only [Disjoined, List.forall_mem_append, List.forall_mem_cons,
    List.pairwise_append, List.pairwise_cons] at h h' ⊢
  refine ⟨⟨h.1.1, ?_, h.1.2.2⟩, h.2.1, ⟨?_, h.2.2.1.2⟩, ?_⟩
  · exact (h.1.2.1.isCompact.union h'.1.2.1.isCompact).of_isClosed_subset
      (isClosed_tsupport _) hl
  · intro e he
    exact (Set.disjoint_union_left.mpr ⟨h.2.2.1.1 e he, h'.2.2.1.1 e he⟩).mono_left hl
  · intro e he
    exact ⟨(Set.disjoint_union_right.mpr
      ⟨(h.2.2.2 e he).1, (h'.2.2.2 e he).1⟩).mono_right hl, (h.2.2.2 e he).2⟩

private theorem moveDisjoined (a : Space) (h : Disjoined w) : Disjoined (Point.move a w) := by
  refine ⟨?_, List.pairwise_map.mpr (h.2.imp ?_)⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact WordN.compact_shift a (h.1 f hf)
  · intro e f hef
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp hef (Point.shift_mem hx) (Point.shift_mem hy)

private theorem cellsDisjoined {ℓ : ℝ} {κ : WordN.Index → Kind V} {c : V × Test → WordN.Index}
    (hd : Tendsto d atTop atTop) (hℓ : 0 < ℓ)
    (hc : ∀ᶠ i in atTop, ∃ H : ℕ, d i = 2 * H * ℓ) (hw : InCells ℓ κ c w) :
    Disjoined w := by
  have hr : ∀ᶠ i in atTop, ∀ e ∈ w, ∀ H : ℕ, d i = 2 * H * ℓ → WordN.Range H (c e) :=
    (eventually_all_finite w.finite_toSet).mpr fun e _ => WordN.eventually_range hd hℓ (c e)
  obtain ⟨i, ⟨H, he⟩, hi⟩ := (hc.and hr).exists
  obtain ⟨δ, hδ, hn⟩ := WordN.nice_cells hℓ hw (fun e he' => hi e he' H he)
  refine ⟨fun e he => WordN.compact_box (hn.inside e he), hn.sep.imp ?_⟩
  intro e f hef
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact hδ.not_ge (by simpa using hef x hx x hy)

theorem lawNode : LawNode := by
  intro V _ _ o W d S p lim
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (lim [] (by simp [Disjoined]))
      tendsto_const_nhds (.of_forall p.empty)
  · intro u u' z v v' f h
    have label (a : V) : Disjoined (u ++ (a,f) :: u') :=
      replaceSlot h h Set.subset_union_left
    refine tendsto_nhds_unique_of_eventuallyEq (lim _ (label _))
      (((lim _ h).const_mul z).add (lim _ (label v'))) ?_
    filter_upwards [eventuallySeparate p.periods h] with i hi
    exact p.linear_label i _ _ _ _ _ _ hi
  · intro u u' z v f g h h'
    have hl : tsupport ⇑(z • f + g) ⊆ tsupport f ∪ tsupport g :=
      (tsupport_add (fun x => z • f x) (⇑g)).trans
        (Set.union_subset_union (tsupport_smul_subset_right (fun _ => z) (⇑f)) Set.Subset.rfl)
    refine tendsto_nhds_unique_of_eventuallyEq (lim _ (replaceSlot h h' hl))
      (((lim _ h).const_mul z).add (lim _ h')) ?_
    filter_upwards [eventuallySeparate p.periods h, eventuallySeparate p.periods h'] with i hi hi'
    exact p.linear_test i _ _ _ _ _ _ hi hi'
  · intro a w w' hw hm
    have hw' : Disjoined w' := Point.eq_move hm ▸ moveDisjoined a hw
    refine tendsto_nhds_unique_of_eventuallyEq (lim _ hw') (lim _ hw) ?_
    filter_upwards [eventuallySeparate p.periods hw] with i hi
    exact p.translation i a w w' hi hm
  · obtain ⟨ℓ, hℓ, hc⟩ := p.cells
    obtain ⟨C, hC⟩ := wordNode cellNode V o d S p ℓ hℓ hc
    refine ⟨ℓ, hℓ, C, fun κ c w hw => ?_⟩
    exact le_of_tendsto (lim w (cellsDisjoined p.periods hℓ hc hw)).norm (hC κ c w hw)

end TargetReconstruction.Words
