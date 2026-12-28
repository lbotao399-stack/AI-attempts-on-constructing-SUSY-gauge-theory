import XuGap.OriginalPairBounds

/-!
# A fixed retained pair along the original filter

The lower threshold uses the square of the number of profiles.
No individual pair is prescribed and no limit exchange is needed.
-/

noncomputable section
open Finset Filter Topology
namespace XuGap

variable {I α : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {bad : I → Finset I} {p : Filter α} [p.NeBot] {c : ℝ}

theorem outside_fixed_pair (P : α → I → I → ℝ) (hc : 0 < c)
    (h : ∀ᶠ a in p, c ≤ outsidePairs bad (P a)) :
    ∃ i j, j ∉ bad i ∧ ∃ᶠ a in p, c / (2 * (Fintype.card I : ℝ)^2) < P a i j := by
  let t := c / (2 * (Fintype.card I : ℝ)^2)
  by_contra hn
  have he : ∀ᶠ a in p, ∀ i, ∀ j ∈ (bad i)ᶜ, P a i j ≤ t := by
    apply eventually_all.mpr
    intro i
    apply (eventually_all_finset _).mpr
    intro j hj
    have hu : ¬∃ᶠ a in p, t < P a i j :=
      fun hu => hn ⟨i,j,mem_compl.mp hj,hu⟩
    exact (not_frequently.mp hu).mono fun _ ha => le_of_not_gt ha
  obtain ⟨a,ha,hb⟩ := (h.and he).exists
  have ht : 0 < t := by unfold t; positivity
  have hv (i : I) : ∑ j ∈ (bad i)ᶜ, P a i j ≤ ∑ _ : I, t := by
    refine (sum_le_sum (hb i)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ht.le)
  have hw := ha.trans (sum_le_sum (s := univ) fun i _ => hv i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hw
  have hi : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hz : (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * t) = c / 2 := by
    unfold t
    field_simp
    ring
  linarith

omit [Nonempty I] in
theorem outside_lower_limit {P : α → I → I → ℝ} {u : I → I → ℝ}
    (h : ∀ᶠ a in p, c ≤ outsidePairs bad (P a))
    (ht : ∀ i j, j ∉ bad i → Tendsto (fun a => P a i j) p (𝓝 (u i j))) :
    c ≤ outsidePairs bad u := by
  have hl : Tendsto (fun a => outsidePairs bad (P a)) p (𝓝 (outsidePairs bad u)) := by
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j hj
    exact ht i j (mem_compl.mp hj)
  exact ge_of_tendsto hl h

end XuGap

#print axioms XuGap.outside_fixed_pair
#print axioms XuGap.outside_lower_limit
