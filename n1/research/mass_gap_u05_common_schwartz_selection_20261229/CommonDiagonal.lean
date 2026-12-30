import XuGap.OriginalU05CommonCountableSubsequence851

/-!
# A common subsequence that works wherever eventual bounds hold

A bad period for one coordinate does not cause that period, or any
other coordinate, to be discarded globally. The modification used
inside the compactness argument is eventually absent on each
controlled coordinate.
-/

noncomputable section
open Filter Topology
namespace XuGap.CommonOS

def Settles (f : ℕ → ℂ) : Prop := ∃ z, Tendsto f atTop (𝓝 z)

theorem Settles.limit {f : ℕ → ℂ} (h : Settles f) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  obtain ⟨z,hz⟩ := h
  rwa [hz.limUnder_eq]

theorem diagonal {I : Type*} [Countable I] (X : ℕ → I → ℂ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, (∃ C, ∀ᶠ n in atTop, ‖X n i‖ ≤ C) →
      Settles (fun n => X (s n) i) := by
  classical
  let J := {i : I // ∃ C, ∀ᶠ n in atTop, ‖X n i‖ ≤ C}
  choose B hB using (fun i : J => i.property)
  let Y : ℕ → J → ℂ := fun n i => if ‖X n i‖ ≤ B i then X n i else 0
  have hy (n : ℕ) (i : J) : ‖Y n i‖ ≤ max (B i) 0 := by
    by_cases h : ‖X n i‖ ≤ B i
    · simp only [Y, if_pos h]
      exact h.trans (le_max_left _ _)
    · simp [Y,h]
  obtain ⟨s,w,hs,-,ht⟩ := NativeSchwartz.originalU05CommonCountableSubsequence851
    Y (fun i => max (B i) 0) hy
  refine ⟨s,hs,fun i h => ⟨_,(ht ⟨i,h⟩).congr' ?_⟩⟩
  filter_upwards [hs.tendsto_atTop.eventually (hB ⟨i,h⟩)] with n hn
  exact if_pos hn

theorem settles_of_close {f : ℕ → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℂ, Settles g ∧
      ∀ᶠ n in atTop, ‖f n - g n‖ < ε) : Settles f := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨g,⟨z,hg⟩,he⟩ := h (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.1 hg.cauchySeq (ε/3) (by positivity)
  refine ⟨max N M,fun m hm n hn => ?_⟩
  have h₁ : dist (f m) (g m) < ε/3 := by
    rw [dist_eq_norm]
    exact hN m ((le_max_left _ _).trans hm)
  have h₂ := hM m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  have h₃ : dist (g n) (f n) < ε/3 := by
    rw [dist_comm,dist_eq_norm]
    exact hN n ((le_max_left _ _).trans hn)
  linarith [dist_triangle (f m) (g m) (f n),dist_triangle (g m) (g n) (f n)]

#print axioms XuGap.CommonOS.Settles
#print axioms XuGap.CommonOS.Settles.limit
#print axioms XuGap.CommonOS.diagonal
#print axioms XuGap.CommonOS.settles_of_close

end XuGap.CommonOS
