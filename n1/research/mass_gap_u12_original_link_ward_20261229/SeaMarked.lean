import XuGap.SeaResolved

/-!
# Marking the fine unit contact in the physical coefficient

Choose the marking independently on each line. The unmarked fine
contact is then a separate entry. In both choices the height cost is
at most the product of the two projected lengths, with constant one.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (hb : m ≤ 1) (u v : Slot n → ℂ)

def marked (m : ℝ) (fine : Bool) (x : ℝ) :=
  (1-(m:ℂ)) * entry U H u v (green U m) x +
    if fine then entry U H u v 1 x else 0

theorem mark_off (m x : ℝ) :
    marked U H u v m false x = (1-(m:ℂ)) * entry U H u v (green U m) x := by
  simp [marked]

include ha hm

theorem mark_on (x : ℝ) :
    marked U H u v m true x = entry U H u v (massive U m)⁻¹ x := by
  simp only [marked,if_true,entry,slice,inverse_contact U ha hm,Matrix.add_mulVec,
    Matrix.smul_mulVec_assoc,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact add_comm _ _

include hb

theorem marked_cost (fine : Bool) (x : ℝ) (hx : x ∈ H.points) :
    height m x * ‖marked U H u v m fine x‖ ≤
      len (u ᵥ* H.P x) * len (v ᵥ* H.P x) := by
  cases fine
  · have h : ‖1-(m:ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hb)]
      exact sub_le_self _ hm.le
    rw [mark_off,norm_mul]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _))
      (height_nonneg _ _)).trans (centred_cost U ha H hm u v x hx)
  · rw [mark_on U ha H hm]
    exact raw_cost U ha H hm u v x hx

theorem marked_heights (fine : Bool) {a b : ℝ} (h₁ : 0 < a) (h₂ : 0 < b)
    (w : ℝ → ℂ) (hw : ∀ x ∈ H.points, (a*b)*‖w x‖ ≤ height m x) :
    ∑ x ∈ H.points, ‖w x‖ * ‖marked U H u v m fine x‖ ≤ (a*b)⁻¹ * (len u * len v) ∧
    ∑ x ∈ H.points, ‖marked U H u v m fine x‖ ≤ m⁻¹ * (len u * len v) :=
  Window.high_vs_mass H.points w _ (height m)
    (fun x => len (u ᵥ* H.P x)) (fun x => len (v ᵥ* H.P x)) h₁ h₂ hm
    (fun x hx => (height_bounds (H.range x hx).1 (H.range x hx).2 hm.le hb).1)
    (marked_cost U ha H hm hb u v fine) hw
    (ends_sum U H u).le (ends_sum U H v).le (len_nonneg _) (len_nonneg _)

#print axioms XuGap.Measured.Sea.marked
#print axioms XuGap.Measured.Sea.mark_off
#print axioms XuGap.Measured.Sea.mark_on
#print axioms XuGap.Measured.Sea.marked_cost
#print axioms XuGap.Measured.Sea.marked_heights

end XuGap.Measured.Sea
