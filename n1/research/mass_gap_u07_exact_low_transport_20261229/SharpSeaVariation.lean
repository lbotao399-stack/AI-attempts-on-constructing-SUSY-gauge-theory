import XuGap.SeaMarked

/-!
# Absolute variation of a change agreeing on a closed low interval

The constant is paid on the open complement. The same proof with
d = m gives the unconditional bound without any agreement.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.Measured.Sea
open scoped Matrix
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (hb : m ≤ 1)
    (u v f g : Slot n → ℂ) (fine : Bool) {d : ℝ}

theorem mark_range (m x : ℝ) (h : x ≤ 1) (hx : d^2 ≤ x) : d ≤ height m x :=
  le_of_sq_le_sq (hx.trans (by
    rw [height_sq ((sq_nonneg _).trans hx) h]
    exact le_add_of_nonneg_right (mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr h))))
      (height_nonneg _ _)

include ha hm hb

theorem variation (hd : 0 < d)
    (he : ∀ x ∈ H.points, d ≤ height m x ∨ marked U H u v m fine x = marked U H f g m fine x) :
    ∑ x ∈ H.points, ‖marked U H u v m fine x - marked U H f g m fine x‖ ≤
      d⁻¹ * (len u * len v + len f * len g) := by
  let w := fun x => if d ≤ height m x then (1:ℂ) else 0
  have hw (x) (_ : x ∈ H.points) : (d*1)*‖w x‖ ≤ height m x := by
    unfold w
    split
    next h => simpa only [mul_one,norm_one] using h
    next => rw [norm_zero,mul_zero]; exact height_nonneg _ _
  have h₁ := (marked_heights U ha H hm hb u v fine hd zero_lt_one w hw).1
  have h₂ := (marked_heights U ha H hm hb f g fine hd zero_lt_one w hw).1
  rw [mul_one] at h₁ h₂
  rw [mul_add]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : d ≤ height m x
  · simp only [w,if_pos h,norm_one,one_mul]
    exact norm_sub_le _ _
  · rw [(he x hx).resolve_left h,sub_self,norm_zero]
    exact add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem variation_mass :
    ∑ x ∈ H.points, ‖marked U H u v m fine x - marked U H f g m fine x‖ ≤
      m⁻¹ * (len u * len v + len f * len g) :=
  variation U ha H hm hb u v f g fine hm fun x hx =>
    Or.inl (height_bounds (H.range x hx).1 (H.range x hx).2 hm.le hb).1

theorem variation_high (hd : 0 < d)
    (he : ∀ x, x ≤ d^2 → marked U H u v m fine x = marked U H f g m fine x) :
    ∑ x ∈ H.points, ‖marked U H u v m fine x - marked U H f g m fine x‖ ≤
      d⁻¹ * (len u * len v + len f * len g) := by
  apply variation U ha H hm hb u v f g fine hd
  intro x hx
  exact (le_total (d^2) x).imp (mark_range m x (H.range x hx).2) (he x)

#print axioms XuGap.SharpLow.mark_range
#print axioms XuGap.SharpLow.variation
#print axioms XuGap.SharpLow.variation_mass
#print axioms XuGap.SharpLow.variation_high

end XuGap.SharpLow
