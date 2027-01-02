import TargetLocalNoise.Short

/-! Only the mass at the origin is on the leading scale. A second envelope may be arbitrarily large where the sensitivity error vanishes. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
open Metric
def allowance (b v d : ℝ) := b + min d 1 * v

structure Moving (Q : E → ℂ) (b v d : ℝ) : Prop where
  base : ‖Q 0‖ ≤ b
  clamp : ∀ z, ‖z‖ ≤ 1 → ‖Q z‖ ≤ b+v
  smooth : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ 6 Q z
  jet : ∀ z, ‖z‖ ≤ 1 → ∀ i : ℕ, i < 6 →
    ‖iteratedFDeriv ℝ (i+1) Q z‖ ≤ v*d*(1+d)^i

theorem Moving.variation {Q : E → ℂ} {b v d : ℝ}
    (hq : Moving Q b v d) (hv : 0 ≤ v) (hd : 0 ≤ d)
    {z : E} (hz : ‖z‖ ≤ 1) : ‖Q z‖ ≤ allowance b v d := by
  rcases le_total d 1 with ht|ht
  · rw [allowance,min_eq_left ht]
    have h := (convex_closedBall (0:E) (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (f:=Q) (C:=v*d) (fun x hx => (hq.smooth x (mem_closedBall_zero_iff.mp hx)).differentiableAt
        (by norm_num))
      (fun x hx => by
        have hg := hq.jet x (mem_closedBall_zero_iff.mp hx) 0 (by decide)
        change ‖iteratedFDeriv ℝ 1 Q x‖ ≤ v*d*(1+d)^0 at hg
        rwa [norm_iteratedFDeriv_one,pow_zero,mul_one] at hg)
      (mem_closedBall_self (by norm_num)) (mem_closedBall_zero_iff.mpr hz)
    rw [sub_zero] at h
    linarith [norm_le_norm_sub_add (Q z) (Q 0), hq.base,
      mul_le_of_le_one_right (mul_nonneg hv hd) hz]
  · rw [allowance,min_eq_right ht,one_mul]
    exact hq.clamp z hz

theorem Moving.density {Q : E → ℂ} {b v d : ℝ}
    (hq : Moving Q b v d) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    Density Q (allowance b v d) d := by
  have hb := (norm_nonneg _).trans hq.base
  intro z hz
  refine ⟨hq.smooth z hz, fun i hi => ?_⟩
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact hq.variation hv hd hz
  | succ i =>
    refine (hq.jet z hz i hi).trans ?_
    rw [pow_succ',← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold allowance
    rcases le_total d 1 with ht|ht
    · rw [min_eq_left ht]
      nlinarith [mul_nonneg (mul_nonneg hd hv) hd]
    · rw [min_eq_right ht]
      nlinarith

end
end TargetLocalNoise

#print axioms TargetLocalNoise.allowance
#print axioms TargetLocalNoise.Moving
#print axioms TargetLocalNoise.Moving.variation
#print axioms TargetLocalNoise.Moving.density
