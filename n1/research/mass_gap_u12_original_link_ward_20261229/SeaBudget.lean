import XuGap.SeaMarked
import XuGap.SeaTotal

/-!
# Quantitative replacement of both endpoints on one gauge draw

The complete variation pays the length of the evolved difference
and the changed fine contact. On a high test there is a different,
direct bound using the counting lengths without evolving the rows.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (hb : m ≤ 1)
    (u v f g : Slot n → ℂ)

theorem entry_left (G : Op n) (x : ℝ) :
    entry U H (u-f) v G x = entry U H u v G x - entry U H f v G x := by
  simp only [entry,slice,Matrix.sub_vecMul,sub_dotProduct]

theorem entry_right (G : Op n) (x : ℝ) :
    entry U H u (v-g) G x = entry U H u v G x - entry U H u g G x := by
  simp only [entry,slice,dualRow,Matrix.mulVec_sub,dotProduct_sub]

theorem marked_left (m : ℝ) (fine : Bool) (x : ℝ) :
    marked U H (u-f) v m fine x = marked U H u v m fine x - marked U H f v m fine x := by
  cases fine <;> simp only [marked,entry_left,mul_sub,Bool.false_eq_true,if_false,if_true] <;> abel

theorem marked_right (m : ℝ) (fine : Bool) (x : ℝ) :
    marked U H u (v-g) m fine x = marked U H u v m fine x - marked U H u g m fine x := by
  cases fine <;> simp only [marked,entry_right,mul_sub,Bool.false_eq_true,if_false,if_true] <;> abel

include ha hm hb

theorem one_end (fine : Bool) :
    (∑ x ∈ H.points, ‖marked U H u v m fine x‖) ≤
      (len (u ᵥ* green U m) + len u) * len v := by
  rw [add_mul]
  apply le_trans _ (add_le_add (green_total U ha H u v hm) (contact_total U ha H u v))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [marked]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have h : ‖1-(m:ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hb)]
      exact sub_le_self _ hm.le
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _)
  · cases fine <;> simp

theorem high_both (fine : Bool) {a b : ℝ} (ha' : 0 < a) (hb' : 0 < b) (w : ℝ → ℂ)
    (hw : ∀ x ∈ H.points, (a*b)*‖w x‖ ≤ height m x) :
    ∑ x ∈ H.points, ‖w x‖ * ‖marked U H u v m fine x - marked U H f g m fine x‖ ≤
      (a*b)⁻¹ * (len (u-f)*len v + len f*len (v-g)) := by
  rw [mul_add]
  apply le_trans _ (add_le_add
    (marked_heights U ha H hm hb (u-f) v fine ha' hb' w hw).1
    (marked_heights U ha H hm hb f (v-g) fine ha' hb' w hw).1)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [marked_left,marked_right,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (norm_nonneg _)

#print axioms XuGap.Measured.Sea.entry_left
#print axioms XuGap.Measured.Sea.entry_right
#print axioms XuGap.Measured.Sea.marked_left
#print axioms XuGap.Measured.Sea.marked_right
#print axioms XuGap.Measured.Sea.one_end
#print axioms XuGap.Measured.Sea.high_both

end XuGap.Measured.Sea
