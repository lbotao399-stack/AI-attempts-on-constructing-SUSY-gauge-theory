import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset BigOperators

namespace MidpointPhase132

/-- A finite sub-probability obtained by a commuting effect. The normalized law
    is at L1 distance at most twice the discarded mass. -/
theorem subprobability_l1 {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = w)
    (h0 : ∀ i, 0 ≤ q i) (hle : ∀ i, q i ≤ p i) :
    ∑ i, |p i - q i / w| ≤ 2 * (1 - w) := by
  have hpt : ∀ i, |p i - q i / w| ≤
      (p i - q i) + (q i / w - q i) := by
    intro i
    have ha : 0 ≤ p i - q i := sub_nonneg.mpr (hle i)
    have hb : 0 ≤ q i / w - q i := by
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hw).2
      nlinarith [mul_nonneg (h0 i) (sub_nonneg.mpr hw1)]
    calc
      |p i - q i / w| = |(p i - q i) - (q i / w - q i)| := by
        congr 1; ring
      _ ≤ |p i - q i| + |q i / w - q i| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    ∑ i, |p i - q i / w| ≤ ∑ i, ((p i - q i) + (q i / w - q i)) :=
      sum_le_sum fun i _ => hpt i
    _ = 2 * (1 - w) := by
      have hn : ∑ i, q i / w = 1 := by
        simp only [div_eq_mul_inv, ← sum_mul, hq, mul_inv_cancel₀ (ne_of_gt hw)]
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hn, hp, hq]
      ring

/-- Antipodal moment: two shifted phases cannot both have small moment. -/
theorem antipodal_moment (z : ℝ) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) (m : ℕ) :
    2 ≤ (1 - z)^m + (1 + z)^m := by
  have hx : 0 ≤ 1 - z := by linarith
  have hy : 0 ≤ 1 + z := by linarith
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hprod : 0 ≤ ((1 - z) - (1 + z)) *
        ((1 - z)^m - (1 + z)^m) := by
      by_cases h : 1 - z ≤ 1 + z
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx h m))
      · have h' : 1 + z ≤ 1 - z := le_of_not_ge h
        exact mul_nonneg (sub_nonneg.mpr h')
          (sub_nonneg.mpr (pow_le_pow_left₀ hy h' m))
    rw [pow_succ, pow_succ]
    nlinarith only [ih, hprod]

/-- If only a set C of roster positions is changed, only pairs incident to C
    can change a shift-comparison. The count bound is independent of the shift. -/
theorem changed_pair_count {ι : Type*} [DecidableEq ι]
    (C O T : Finset ι) (d : ι ≃ ι)
    (h : ∀ e ∈ T, e ∈ O ∨ e ∈ C ∨ d e ∈ C) :
    T.card ≤ O.card + 2 * C.card := by
  classical
  have hs : T ⊆ O ∪ (C ∪ C.map d.symm.toEmbedding) := by
    intro e he
    rcases h e he with ho | hc | hd
    · exact mem_union_left _ ho
    · exact mem_union_right _ (mem_union_left _ hc)
    · apply mem_union_right
      apply mem_union_right
      exact mem_map.mpr ⟨d e, hd, by simp⟩
  calc
    T.card ≤ (O ∪ (C ∪ C.map d.symm.toEmbedding)).card := card_le_card hs
    _ ≤ O.card + (C ∪ C.map d.symm.toEmbedding).card := card_union_le _ _
    _ ≤ O.card + (C.card + (C.map d.symm.toEmbedding).card) :=
      Nat.add_le_add_left (card_union_le _ _) _
    _ = _ := by simp; omega

/-- Rephasing bandwidth preserves annulus membership with an enlarged gate. -/
theorem annulus_enlarged (b b' lo hi r : ℝ)
    (hlo : lo ≤ b) (hhi : b ≤ hi) (hr : |b'-b| ≤ r) :
    lo-r ≤ b' ∧ b' ≤ hi+r := by
  have ⟨h₁,h₂⟩ := abs_le.mp hr
  constructor <;> linarith

#print axioms subprobability_l1
#print axioms antipodal_moment
#print axioms changed_pair_count
#print axioms annulus_enlarged
end MidpointPhase132
