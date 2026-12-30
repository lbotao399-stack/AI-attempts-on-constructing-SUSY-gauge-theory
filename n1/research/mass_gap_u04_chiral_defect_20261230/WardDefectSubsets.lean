import XuGap.WardDefectRetain
import Mathlib.Data.Finset.Powerset

/-!
# Preserve the multiplicity of every low subset

This works below any spectral level h. The level need not be a lower
bound on any singular value. The vacuum can vanish.
-/

noncomputable section
open Finset
open scoped BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

theorem low_product (u : Finset I) {h b : ℝ} (hb : 0 < b)
    (hu : ∀ i ∈ u, singular A i ≤ h) :
    (∏ i, singular A i) ≤ (h/b)^u.card * raised (singular A) u b := by
  rw [← prod_mul_prod_compl u,raised,← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun i _ => Real.sqrt_nonneg _))
  rw [← prod_const]
  exact prod_le_prod (fun i _ => Real.sqrt_nonneg _) hu

theorem low_subsets (q d : ℕ) (hd : d ≤ q) {h b : ℝ} (hb : 0 < b)
    (s : Finset I) (hs : ∀ i ∈ s, singular A i ≤ h) :
    (s.card.choose d : ℝ) * (∏ i, singular A i)^(2*p) ≤
      ((h/b)^d)^(2*p) * retained A p q b := by
  let g (u : Finset I) := if u.card ≤ q then monomial A p b u else 0
  have hsub : ∑ u ∈ powersetCard d s, g u ≤ retained A p q b :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => by
      unfold g
      split
      · exact monomial_nn _ _ _ _
      · exact le_rfl)
  have he : (s.card.choose d : ℝ) * (∏ i, singular A i)^(2*p) =
      ∑ _u ∈ powersetCard d s, (∏ i, singular A i)^(2*p) := by
    rw [sum_const,card_powersetCard,nsmul_eq_mul]
  rw [he]
  have hn : 0 ≤ ((h/b)^d)^(2*p) := by rw [show 2*p = p*2 by omega,pow_mul]; exact sq_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left hsub hn)
  rw [mul_sum]
  apply sum_le_sum
  intro u hu
  obtain ⟨hut,hud⟩ := mem_powersetCard.mp hu
  have hi := low_product A u hb (fun i hi => hs i (hut hi))
  have hj := pow_le_pow_left₀ (prod_nonneg (fun i _ => Real.sqrt_nonneg _)) hi (2*p)
  rw [mul_pow,hud] at hj
  simpa only [g,if_pos (hud.le.trans hd),monomial] using hj

#print axioms XuGap.WardDefect.low_product
#print axioms XuGap.WardDefect.low_subsets

end XuGap.WardDefect
