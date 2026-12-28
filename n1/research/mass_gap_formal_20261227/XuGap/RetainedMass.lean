import XuGap.ProfileMinor

/-!
# Sharp mass bookkeeping for discarded profile pairs

The exact row sum removes the slack in the generic Bessel
interface. The discarded weight can be measured locally or
averaged against the actual projected mass.
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {I : Type} [Fintype I] [DecidableEq I] {bad : I → Finset I}
    {t : I → ℝ} {u : I → I → ℝ}

theorem retained_row_lower (hm : ∑ i, t i = 2)
    (hu : ∀ i j, 0 ≤ u i j) (hb : ∀ i, ∑ j, u i j ≤ t i) (i : I) :
    t i - t i * (∑ j ∈ bad i, t j) ≤ ∑ j ∈ (bad i)ᶜ, pairMinor t u i j := by
  have h₀ := (sum_le_sum_of_subset_of_nonneg (subset_univ (bad i)ᶜ)
    (fun j _ _ => hu i j)).trans (hb i)
  have he := sum_add_sum_compl (bad i) t
  rw [hm] at he
  simp only [pairMinor,sum_sub_distrib,← mul_sum]
  linarith only [h₀,congrArg (fun z => t i * z) he]

theorem retained_mass_lower (hm : ∑ i, t i = 2)
    (hu : ∀ i j, 0 ≤ u i j) (hb : ∀ i, ∑ j, u i j ≤ t i) :
    2 - ∑ i, t i * (∑ j ∈ bad i, t j) ≤ outsidePairs bad (pairMinor t u) := by
  have he := sum_le_sum (s := univ) (fun i _ =>
    retained_row_lower (bad := bad) hm hu hb i)
  rwa [sum_sub_distrib,hm] at he

theorem retained_local_lower (ht : ∀ i, 0 ≤ t i) (hm : ∑ i, t i = 2)
    (hu : ∀ i j, 0 ≤ u i j) (hb : ∀ i, ∑ j, u i j ≤ t i)
    {δ : ℝ} (hd : ∀ i, ∑ j ∈ bad i, t j ≤ δ) :
    2 * (1-δ) ≤ outsidePairs bad (pairMinor t u) := by
  apply le_trans _ (retained_mass_lower hm hu hb)
  have he := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hd i) (ht i))
  rw [← sum_mul, hm] at he
  linarith

theorem retained_mass_upper (hm : ∑ i, t i = 2)
    (hb : ∀ i, ∑ j, u i j = t i) (hn : ∀ i j, 0 ≤ pairMinor t u i j) :
    outsidePairs bad (pairMinor t u) ≤ 2 := by
  have he (i : I) : ∑ j, pairMinor t u i j = t i := by
    simp only [pairMinor, sum_sub_distrib, ← mul_sum, hm, hb]
    ring
  rw [← hm]
  apply sum_le_sum
  intro i _
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hn i j)).trans_eq (he i)

end XuGap

#print axioms XuGap.retained_row_lower
#print axioms XuGap.retained_mass_lower
#print axioms XuGap.retained_local_lower
#print axioms XuGap.retained_mass_upper
