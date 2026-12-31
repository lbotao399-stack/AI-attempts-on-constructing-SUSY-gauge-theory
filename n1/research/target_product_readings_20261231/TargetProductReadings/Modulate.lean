import TargetProductReadings.Phase

/-! Modulation of a compact test by an individual wave preserves its support. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def shifted (P : X →L[ℝ] E) (b : TestSpace X) (hb : HasCompactSupport b) (ξ : E) :
    TestSpace X :=
  (hb.mul_right (f' := fun y => wave (P y) ξ)).toSchwartzMap
    ((b.smooth ⊤).mul (smooth_character P ξ))

theorem shifted_apply (P : X →L[ℝ] E) (b : TestSpace X) (hb : HasCompactSupport b)
    (ξ : E) (x : X) : shifted P b hb ξ x = b x * wave (P x) ξ := rfl

theorem shifted_support (P : X →L[ℝ] E) (b : TestSpace X) (hb : HasCompactSupport b)
    (ξ : E) : tsupport (shifted P b hb ξ) ⊆ tsupport b :=
  tsupport_mul_subset_left (f := b) (g := fun x => wave (P x) ξ)

end
end TargetReconstruction.UniformOrder
