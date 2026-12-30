import XuGap.SeaBudget
import XuGap.SeaSkew
import XuGap.WardSeaWick
import XuGap.WindowDraw

/-!
# Two-end variation with a common pair of budgets

The mass bound pays the uncut coefficient. The high test of the
comparison is paid without a mass denominator. For the variation,
use exactly one evolved error row and one unchanged ordinary length.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (hb : m ≤ 1)
    (u v f g : Slot n → ℂ)

def jump (m : ℝ) := len (u ᵥ* green U m) + len u

theorem jump_nonneg (m : ℝ) : 0 ≤ jump U u m := add_nonneg (len_nonneg _) (len_nonneg _)

include ha hm hb

theorem other_end (fine : Bool) :
    (∑ x ∈ H.points, ‖marked U H u v m fine x‖) ≤ jump U v m * len u := by
  simp only [marked_skew U ha H hm u v,norm_neg]
  exact one_end U ha H hm hb v u fine

theorem change_both (fine : Bool) {L : ℝ} (hL : 0 ≤ L)
    (w : ℝ → ℂ) (hw : ∀ x ∈ H.points, ‖w x‖ ≤ L) :
    ∑ x ∈ H.points, ‖w x‖ * ‖marked U H u v m fine x - marked U H f g m fine x‖ ≤
      L * (jump U (u-f) m * len v + jump U (v-g) m * len f) := by
  apply Window.two_ends H.points w _ (marked U H f v m fine) _ hL hw
  · simp only [← marked_left U H u v f]
    exact one_end U ha H hm hb (u-f) v fine
  · simp only [← marked_right U H f v g]
    exact other_end U ha H hm hb f (v-g) fine

theorem high_cost (fine : Bool) {γ : ℝ} (hγ : 0 < γ)
    (w : ℝ → ℂ) (hw : ∀ x ∈ H.points, γ*‖w x‖ ≤ height m x) :
    ∑ x ∈ H.points, ‖w x‖ * ‖marked U H u v m fine x‖ ≤ γ⁻¹ * (len u * len v) := by
  simpa only [mul_one] using
    (marked_heights U ha H hm hb u v fine hγ zero_lt_one w (by simpa only [mul_one] using hw)).1

theorem whole_cost (fine : Bool) :
    ∑ x ∈ H.points, ‖marked U H u v m fine x‖ ≤ m⁻¹ * (len u * len v) :=
  (marked_heights U ha H hm hb u v fine hm zero_lt_one (fun _ => 0)
    (fun x _ => by rw [norm_zero,mul_zero]; exact height_nonneg _ _)).2

include H in
theorem uncut_cost : ‖uncut U m u v‖ ≤ m⁻¹ * (len u * len v) := by
  rw [uncut_heights U H]
  refine (norm_sum_le _ _).trans ?_
  simpa only [mark_on U ha H hm] using whole_cost U ha H hm hb u v true

#print axioms XuGap.Measured.Sea.jump
#print axioms XuGap.Measured.Sea.jump_nonneg
#print axioms XuGap.Measured.Sea.other_end
#print axioms XuGap.Measured.Sea.change_both
#print axioms XuGap.Measured.Sea.high_cost
#print axioms XuGap.Measured.Sea.whole_cost
#print axioms XuGap.Measured.Sea.uncut_cost

end XuGap.Measured.Sea
