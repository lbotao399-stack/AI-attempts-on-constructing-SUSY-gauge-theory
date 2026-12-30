import Recon.Proof.SortedAverage

/-!
# The node `Sorted`: invariants with at most three letters are contractions with `δ` and `ε`

`low_contr`: the average over the signed permutations sends a word of weight at most `11` to a contraction; four letters weigh at least `12`.
The form with numbers, for the tables, is `sorted_rw`, `sorted_lw` in `SortTools.lean`.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- **An invariant of weight at most `11` is a combination of contractions.** -/
theorem low_contr {N : ℕ} (hN : N ≤ 11) {x : Alg} (h : x ∈ Low N) : x ∈ Submodule.span ℂ (Contr N) := by
  refine fix_mem (T := avP ∘ₗ avD) h.1 (by rw [LinearMap.comp_apply, avD_inv (low_inv h), avP_inv (low_inv h)]) ?_
  rintro L ⟨hn, hg, hw⟩
  rw [LinearMap.comp_apply]
  match L, hn, hg, hw with
  | [l], _, _, _ => rw [av_one, map_zero]; exact zero_mem _
  | [l, l'], _, hg, hw =>
    have w : l.wt + l'.wt ≤ N := by simpa [wt] using hw
    exact Submodule.span_mono (Set.singleton_subset_iff.2
      (.inl ⟨(l.1, l.2.2), (l'.1, l'.2.2), hg l (by simp), hg l' (by simp), w, rfl⟩)) (av_two l l')
  | [l, l', m], _, hg, hw =>
    have w : l.wt + l'.wt + m.wt ≤ N := by simpa [wt, ← add_assoc] using hw
    exact Submodule.span_mono (Set.singleton_subset_iff.2
      (.inr ⟨(l.1, l.2.2), (l'.1, l'.2.2), (m.1, m.2.2), hg l (by simp), hg l' (by simp), hg m (by simp), w, rfl⟩)) (av_three l l' m)
  | l :: l' :: m :: m' :: L, _, hg, hw =>
    have a := good_wt (hg l (by simp)); have b := good_wt (hg l' (by simp)); have c := good_wt (hg m (by simp)); have d := good_wt (hg m' (by simp))
    simp only [wt, List.map_cons, List.sum_cons] at hw
    omega

theorem contr_weights {N : ℕ} {y : Alg} (h : y ∈ Contr N) : (∃ r, RW r y) ∧ ∃ l, LW l y := by
  rcases h with ⟨s, t, -, -, -, rfl⟩ | ⟨s, t, u, -, -, -, -, rfl⟩
  exacts [⟨⟨_, rw_two s t⟩, _, lw_two s t⟩, ⟨⟨_, rw_three s t u⟩, _, lw_three s t u⟩]

/-- **The node `Sorted`.** -/
theorem sorted : Sorted := fun N hN r x h hr => by
  have a := select_set (fun w => (rotA (1, Sl2.dg w)).toLinearMap) (fun y hy => (contr_weights hy).1) (low_contr hN h) hr
  refine ⟨a, fun l hl => ?_⟩
  refine Submodule.span_mono ?_ (select_set (fun w => (rotA (Sl2.dg w, 1)).toLinearMap) (fun y hy => (contr_weights hy.1).2) a hl)
  rintro y ⟨⟨hy, hr⟩, hl⟩
  exact ⟨hy, hr, hl⟩

example : Sorted := sorted

end Recon.Free

#print axioms Recon.Free.sorted
