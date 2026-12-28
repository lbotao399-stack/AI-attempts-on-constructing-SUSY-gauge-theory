import XuGap.MagneticRows

/-!
# From the Bessel estimate on rows to a partition of unity

The row labels can include spin and color. Both weights use
half of the complex trace.
-/
noncomputable section
open Finset
namespace XuGap
variable {I X : Type} [Fintype I] [Fintype X]

def boxWeight (f : I → X → ℝ) (w : X → ℝ) (i : I) := ∑ x, f i x * w x

def boxOverlap (f : I → X → ℝ) (b : X → X → ℝ) (i j : I) :=
  ∑ x, f i x * boxWeight f (b x) j

variable {bad : I → Finset I} {f : I → X → ℝ}
    {w : X → ℝ} {b : X → X → ℝ}

structure FrameMass (w : X → ℝ) (b : X → X → ℝ) : Prop where
  positive : ∀ x, 0 ≤ w x
  mass : 7/4 ≤ ∑ x, w x
  overlap : ∀ x y, 0 ≤ b x y
  bessel : ∀ x, ∑ y, b x y ≤ w x

structure TestPartition (f : I → X → ℝ) : Prop where
  positive : ∀ i x, 0 ≤ f i x
  covers : ∀ x, ∑ i, f i x = 1

theorem TestPartition.total (h : TestPartition f) (v : X → ℝ) :
    ∑ i, boxWeight f v i = ∑ x, v x := by
  simp only [boxWeight]
  rw [sum_comm]
  simp only [← sum_mul,h.covers,one_mul]

theorem FrameMass.coarse (g : FrameMass w b) (h : TestPartition f)
    (l : ∀ i, ∑ j ∈ bad i, boxWeight f w j ≤ 1/4) :
    MagneticRows bad (boxWeight f w) (boxOverlap f b) where
  positive i := sum_nonneg fun x _ => mul_nonneg (h.positive i x) (g.positive x)
  mass := by rw [h.total]; exact g.mass
  localMass := l
  overlap i j := sum_nonneg fun x _ => mul_nonneg (h.positive i x)
    (sum_nonneg fun y _ => mul_nonneg (h.positive j y) (g.overlap x y))
  bessel i := by
    simp only [boxOverlap]
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    rw [← mul_sum,h.total]
    exact mul_le_mul_of_nonneg_left (g.bessel x) (h.positive i x)

#print axioms XuGap.TestPartition.total
#print axioms XuGap.FrameMass.coarse
end XuGap
