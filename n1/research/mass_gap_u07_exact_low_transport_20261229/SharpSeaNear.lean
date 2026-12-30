import XuGap.SharpSeaRepair
import XuGap.SharpSeaVariation

/-!
# A simultaneous low and high estimate at all original heights

The pass band price only pays for the error of the approximate
identity on the low space. The complement uses a direct inverse
bound. Both rows are changed and either fine flag is allowed.
-/

noncomputable section
open LinearMap XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.Measured.Sea
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] (U : Config n)
    {β m : ℝ} (ha : gaugeDensity β U ≠ 0) (H : Heights (square U))
    (hm : 0 < m) (hb : m ≤ 1)
    (u v : Slot n → ℂ) (T : Fine n →ₗ[ℂ] Fine n) (fine : Bool)
    {d : ℝ} (hd : 0 < d)

include ha hm hb hd in
theorem variation_near :
    let M := remedy U (d^2) T
    ∑ t ∈ H.points, ‖marked U H u v m fine t - marked U H (pull T u) (pull T v) m fine t‖ ≤
    d⁻¹ * (len u * len v + len (pull T u) * len (pull T v)) +
    m⁻¹ * (len (pull M u) * len v + len (pull M v) * len (pull T u)) := by
  let M := remedy U (d^2) T
  let w := fun t => if d^2 ≤ t then (1:ℂ) else 0
  have hw (t) (ht : t ∈ H.points) : d * ‖w t‖ ≤ height m t := by
    unfold w
    split
    next h =>
      rw [norm_one,mul_one]
      exact mark_range m t (H.range t ht).2 h
    next => rw [norm_zero,mul_zero]; exact height_nonneg _ _
  have h₁ := high_cost U ha H hm hb u v fine hd w hw
  have h₂ := high_cost U ha H hm hb (pull T u) (pull T v) fine hd w hw
  have h₃ := whole_cost U ha H hm hb (pull M u) v fine
  have h₄ := whole_cost U ha H hm hb (pull M v) (pull T u) fine
  dsimp only
  rw [mul_add,mul_add]
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄))
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : d^2 ≤ t
  · simp only [w,if_pos ht,norm_one,one_mul]
    exact (norm_sub_le _ _).trans (le_add_of_nonneg_right (by positivity))
  · simp only [w,if_neg ht,norm_zero,zero_mul,zero_add]
    exact residual_pair U (d^2) T ha H u v fine (lt_of_not_ge ht).le hm

#print axioms XuGap.SharpLow.variation_near

end XuGap.SharpLow
