import XuGap.SharpSeaThreshold

/-!
# Caps on the two absolute height sums

This is the positive mass floor. It is used only as a finite product
bound when another line pays the error.
-/

noncomputable section
open MeasureTheory XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.Measured.Sea XuGap.OriginalMeasure
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]

theorem sum_leg (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (hb : m ≤ 1) (u v : Slot n → ℂ) (f : Bool) :
    (∑ x ∈ H.points, ‖marked U H u v m f x‖) ≤ m⁻¹ * (len u * len v) :=
  (marked_heights U ha H hm hb u v f hm hm (fun _ => 0)
    (fun x _ => by rw [norm_zero,mul_zero]; exact height_nonneg _ _)).2

variable (S : Experiment n I Ω) (T : Ω → Fine n →ₗ[ℂ] Fine n) {R K : ℝ}
    (hk : 0 ≤ K) (ht : ∀ ω x, ‖T ω x‖ ≤ K * ‖x‖)
    (i j : I) (z : Ω) (hz : gaugeDensity S.β (S.D.link z) ≠ 0)
    (hu : len (S.r i z) ≤ R) (hv : len (S.r j z) ≤ R)
include hk ht hz hu hv

theorem screen_caps (H : Heights (square (S.D.link z))) :
    let D := (substitute S T).screen z H
    (∑ x ∈ D.grid, ‖D.actual i j x‖) + (∑ x ∈ D.grid, ‖D.refLine i j x‖) ≤
      S.m⁻¹ * costScale K R := by
  have h := add_le_add
    (sum_leg (S.D.link z) hz H S.pos S.small (S.r i z) (S.r j z) (S.fine i j))
    (sum_leg (S.D.link z) hz H S.pos S.small (pull (T z) (S.r i z))
      (pull (T z) (S.r j z)) (S.fine i j))
  rw [← mul_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (cost_bound hk (T z) (ht z) hu hv)
    (inv_nonneg.mpr S.pos.le))

theorem leg_caps :
    let D := (substitute S T).showAt z
    (∑ x ∈ D.grid, ‖D.actual i j x‖) ≤ S.m⁻¹ * costScale K R ∧
    (∑ x ∈ D.grid, ‖D.refLine i j x‖) ≤ S.m⁻¹ * costScale K R := by
  rw [(substitute S T).show_eq z hz]
  have h := screen_caps S T hk ht i j z hz hu hv (seaHeights _ hz)
  exact ⟨(le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans h,
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans h⟩

#print axioms XuGap.SharpLow.sum_leg
#print axioms XuGap.SharpLow.screen_caps
#print axioms XuGap.SharpLow.leg_caps

end XuGap.SharpLow
