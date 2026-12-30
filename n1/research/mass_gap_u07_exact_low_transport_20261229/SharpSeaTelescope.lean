import XuGap.WindowVariation

/-!
# Varying each leg at its own price

A degree r word pays a sum of r costs. This avoids multiplying the
sum by another factor r when events or low errors vary between legs.
-/

noncomputable section
open XuGap.Measured.Window
namespace XuGap.SharpLow

variable {J H R : Type*} [NormedField R] [Fintype J] [DecidableEq J]
    (t : J → Finset H) (a b : J → H → R) {M : ℝ}
    (ha : ∀ j, (∑ v ∈ t j, ‖a j v‖) ≤ M)
    (hb : ∀ j, (∑ v ∈ t j, ‖b j v‖) ≤ M)
include ha hb

theorem subset_sum_price (s : Finset J) :
    (∑ c ∈ Fintype.piFinset t, ‖tensor (changed s a b) c - tensor b c‖) ≤
      (∑ j ∈ s, ∑ v ∈ t j, ‖a j v - b j v‖) * M ^ (Fintype.card J - 1) := by
  induction s using Finset.induction_on with
  | empty => simp [tensor, changed]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_mul]
    let e := fun j => ∑ v ∈ t j, ‖a j v - b j v‖
    have he : 0 ≤ e i := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hd : (∑ c ∈ Fintype.piFinset t, ‖tensor (deltaAt i s a b) c‖) ≤
        e i * M ^ (Fintype.card J - 1) := by
      rw [tensor_norm,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _) he
      · simp only [deltaAt,if_true,e,le_refl]
      · rw [← Finset.card_univ,← Finset.card_erase_of_mem (Finset.mem_univ i),
          ← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
        intro j hj
        rw [show deltaAt i s a b j = changed s a b j from
          funext fun v => if_neg (Finset.mem_erase.mp hj).1]
        by_cases h : j ∈ s
        · simpa only [changed,if_pos h] using ha j
        · simpa only [changed,if_neg h] using hb j
    refine le_trans ?_ (add_le_add hd ih)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← change_one s a b c i hi]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem sum_price {L : ℝ} (w : (J → H) → R) (hL : 0 ≤ L)
    (hw : ∀ c ∈ Fintype.piFinset t, ‖w c‖ ≤ L) :
    (∑ c ∈ Fintype.piFinset t, ‖w c * tensor a c - w c * tensor b c‖) ≤
      L * ((∑ j, ∑ v ∈ t j, ‖a j v - b j v‖) * M ^ (Fintype.card J - 1)) := by
  have eq : changed Finset.univ a b = a := by funext i; simp [changed]
  have h := subset_sum_price t a b ha hb Finset.univ
  rw [eq] at h
  exact common_multiplier _ _ _ _ hL hw h

#print axioms XuGap.SharpLow.subset_sum_price
#print axioms XuGap.SharpLow.sum_price

end XuGap.SharpLow
