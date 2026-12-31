import ChargeLimit.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extract finite arrays with a small normalized sum. The limits in
the separation and in the ultraviolet parameter are iterated. In
particular there is no uniform estimate on growing arrays. -/
noncomputable section
open Filter
namespace ChargeLimit

structure Clusters (K : ℕ → ℕ → ℕ → ℝ) : Prop where
  symm : ∀ n i j, K n i j = K n j i
  bounded : ∃ C, ∀ i, ∀ᶠ n in atTop, K n i i ≤ C
  separated : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, K n i j ≤ ε

namespace Clusters
variable {K : ℕ → ℕ → ℕ → ℝ} (h : Clusters K)
include h

lemma sparse {δ C : ℝ} (hd : 0 < δ) (hb : ∀ i, ∀ᶠ n in atTop, K n i i ≤ C) (N : ℕ) :
    ∃ I : Finset ℕ, I.card = N ∧ ∀ᶠ n in atTop,
      (∑ i ∈ I, ∑ j ∈ I, K n i j) ≤ N*C + (N:ℝ)^2 * δ := by
  induction N with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ N ih =>
    obtain ⟨I,hi,hs⟩ := ih
    obtain ⟨q,hq⟩ := I.exists_nat_subset_range
    have hf : ∀ᶠ j in atTop, ∀ i ∈ I, ∀ᶠ n in atTop, K n i j ≤ δ :=
      I.eventually_all.mpr fun i _ => h.separated i δ hd
    obtain ⟨j,hj,hk⟩ := (hf.and (eventually_ge_atTop q)).exists
    have he : j ∉ I := fun hj' => hk.not_gt (Finset.mem_range.mp (hq hj'))
    refine ⟨insert j I,by rw [Finset.card_insert_of_notMem he,hi],?_⟩
    filter_upwards [hs,hb j,I.eventually_all.mpr hj] with n hn hn' hu
    have hl := I.sum_le_card_nsmul (fun i => K n i j) δ hu
    rw [hi,nsmul_eq_mul] at hl
    have hr : (∑ i ∈ I, K n j i) = ∑ i ∈ I, K n i j :=
      Finset.sum_congr rfl fun i _ => h.symm n j i
    simp only [Finset.sum_insert he,Finset.sum_add_distrib,hr,Nat.cast_succ]
    linarith

theorem small {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Finset ℕ, I.Nonempty ∧ ∀ᶠ n in atTop,
      (∑ i ∈ I, ∑ j ∈ I, K n i j) ≤ (I.card:ℝ)^2 * ε := by
  obtain ⟨C,hc⟩ := h.bounded
  obtain ⟨N,hn⟩ := exists_nat_gt (max 0 (C / (ε/2)))
  have hp : (0:ℝ) < N := (le_max_left _ _).trans_lt hn
  have hu : C < N * (ε/2) := (div_lt_iff₀ (half_pos hε)).mp ((le_max_right _ _).trans_lt hn)
  obtain ⟨I,hi,hs⟩ := h.sparse (half_pos hε) hc N
  refine ⟨I,Finset.card_pos.mp (by rw [hi]; exact_mod_cast hp),?_⟩
  filter_upwards [hs] with n hk
  rw [hi]
  linarith [mul_lt_mul_of_pos_left hu hp]

end Clusters
end ChargeLimit
