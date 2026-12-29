import XuGap.WindowTelescope

/-!
# Fine variation, including joint masks on the entire height tuple

Restriction or identification of heights can be imposed by the mask.
No independence of the actual random entries is used.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.Measured.Window

variable {J H R : Type*} [Fintype J] [NormedField R]

def rate (n : ℕ) (M : ℝ) := (n : ℝ) * M ^ (n-1)

variable [DecidableEq J]

theorem subset_change (t : J → Finset H) (a b : J → H → R) {M e : ℝ}
    (he : 0 ≤ e) (ha : ∀ j, (∑ v ∈ t j, ‖a j v‖) ≤ M)
    (hb : ∀ j, (∑ v ∈ t j, ‖b j v‖) ≤ M)
    (hd : ∀ j, (∑ v ∈ t j, ‖a j v - b j v‖) ≤ e)
    (s : Finset J) :
    (∑ c ∈ Fintype.piFinset t, ‖tensor (changed s a b) c - tensor b c‖) ≤
      s.card * (e * M ^ (Fintype.card J - 1)) := by
  induction s using Finset.induction_on with
  | empty => simp [tensor, changed]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine le_trans ?_ (add_le_add (delta_cost t s a b he ha hb hd i) ih)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← change_one s a b c i hi]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem tensor_variation (t : J → Finset H) (a b : J → H → R) {M e : ℝ}
    (he : 0 ≤ e) (ha : ∀ j, (∑ v ∈ t j, ‖a j v‖) ≤ M)
    (hb : ∀ j, (∑ v ∈ t j, ‖b j v‖) ≤ M)
    (hd : ∀ j, (∑ v ∈ t j, ‖a j v - b j v‖) ≤ e) :
    (∑ c ∈ Fintype.piFinset t, ‖tensor a c - tensor b c‖) ≤
      rate (Fintype.card J) M * e := by
  have eq : changed Finset.univ a b = a := by funext i; simp [changed]
  have h := subset_change t a b he ha hb hd Finset.univ
  rw [eq, Finset.card_univ] at h
  exact h.trans_eq (by unfold rate; ring)

theorem joint_mask (s : Finset H) (w a : H → R) :
    ‖∑ c ∈ s, w c * a c‖ ≤ ∑ c ∈ s, ‖w c‖ * ‖a c‖ := line_norm _ _ _

theorem common_multiplier (s : Finset H) (a b w : H → R) {L C : ℝ}
    (hL : 0 ≤ L) (hw : ∀ c ∈ s, ‖w c‖ ≤ L)
    (h : (∑ c ∈ s, ‖a c - b c‖) ≤ C) :
    (∑ c ∈ s, ‖w c * a c - w c * b c‖) ≤ L * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hL)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hw c hc) (norm_nonneg _)

#print axioms XuGap.Measured.Window.rate
#print axioms XuGap.Measured.Window.subset_change
#print axioms XuGap.Measured.Window.tensor_variation
#print axioms XuGap.Measured.Window.joint_mask
#print axioms XuGap.Measured.Window.common_multiplier

end XuGap.Measured.Window
