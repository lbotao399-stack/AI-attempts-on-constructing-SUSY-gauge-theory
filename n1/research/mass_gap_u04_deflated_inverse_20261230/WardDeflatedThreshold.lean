import XuGap.WardDeflatedDual

/-!
# A threshold on the next slot attains the finite dual, including ties
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

theorem threshold_split (u : Finset I) {t : ℝ} (hl : ∀ i ∈ u, t ≤ x i)
    (hr : ∀ j ∈ uᶜ, x j ≤ t) :
    threshold x u.card t = spare x u := by
  have h₁ : (∑ i ∈ u, min (x i) t) = u.card * t := by
    rw [Finset.sum_congr (s₁ := u) rfl (fun i h => min_eq_right (hl i h))]
    simp
  have h₂ : (∑ i ∈ uᶜ, min (x i) t) = ∑ i ∈ uᶜ, x i :=
    Finset.sum_congr rfl (fun j h => min_eq_left (hr j h))
  rw [threshold,spare,← Finset.sum_add_sum_compl u,h₁,h₂]
  ring

theorem threshold_witness (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ threshold x k t = residual x k := by
  by_cases h : k < Fintype.card I
  · obtain ⟨u,_,hu,hl⟩ := cheapest (fun i => -x i) Finset.univ k
      (by rw [Finset.card_univ]; exact h.le)
    have hn : uᶜ.Nonempty := by
      rw [← Finset.card_pos,Finset.card_compl,hu]
      omega
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ x hn
    refine ⟨x j,hx j,le_antisymm (dual_cut _ _ (hx j)) ?_⟩
    rw [← hu,threshold_split x u _ hmax]
    · exact residual_le x le_rfl
    · exact fun i hi => neg_le_neg_iff.mp (hl i hi j (Finset.mem_univ _) (Finset.mem_compl.mp hj))
  refine ⟨0,le_rfl,le_antisymm (dual_cut _ _ le_rfl) ?_⟩
  have h0 := residual_le x (u := Finset.univ) (k := k)
    (by rw [Finset.card_univ]; omega)
  have he : threshold x k 0 = 1 := by simp [threshold,fun i => min_eq_right (hx i)]
  rw [he]
  simpa [spare] using h0

theorem fractional_min {z : I → ℝ} {k : ℕ} (hx : ∀ i, 0 ≤ x i) (hz : Fits z k) :
    residual x k ≤ remaining x z := by
  obtain ⟨t,ht,he⟩ := threshold_witness x hx k
  rw [← he]
  exact dual_bound _ ht hz

#print axioms XuGap.WardDeflated.threshold_split
#print axioms XuGap.WardDeflated.threshold_witness
#print axioms XuGap.WardDeflated.fractional_min

end XuGap.WardDeflated
