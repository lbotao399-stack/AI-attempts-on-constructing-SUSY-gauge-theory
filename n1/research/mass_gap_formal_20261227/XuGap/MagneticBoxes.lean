import XuGap.MagneticPartition

/-!
# Bounding discarded mass before passing to the collision limit

The box for a profile contains the support of every discarded
partner. The row bound and the number of rows in such a box are
the only spatial estimates used here.
-/
noncomputable section
open Finset
namespace XuGap
variable {I X : Type} [Fintype I] [Fintype X]
variable {bad : I → Finset I} {f : I → X → ℝ}
    {w : X → ℝ} {b : X → X → ℝ} {B : I → Finset X} {ρ : ℝ}

def CoversDiscarded (bad : I → Finset I) (B : I → Finset X) (f : I → X → ℝ) : Prop :=
  ∀ i j, j ∈ bad i → ∀ x, x ∉ B i → f j x = 0

theorem TestPartition.window (h : TestPartition f) (c : CoversDiscarded bad B f)
    (p : ∀ x, 0 ≤ w x) (i : I) :
    ∑ j ∈ bad i, boxWeight f w j ≤ ∑ x ∈ B i, w x := by
  simp only [boxWeight]
  rw [sum_comm]
  have a : ∑ x ∈ B i, ∑ j ∈ bad i, f j x * w x =
      ∑ x, ∑ j ∈ bad i, f j x * w x := by
    exact sum_subset (subset_univ _) fun x _ hx =>
      sum_eq_zero fun j hj => by rw [c i j hj x hx,zero_mul]
  rw [← a]
  apply sum_le_sum
  intro x _
  rw [← sum_mul]
  have u : ∑ j ∈ bad i, f j x ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => h.positive j x)).trans (h.covers x).le
  exact mul_le_of_le_one_left (p x) u

theorem FrameMass.windows [DecidableEq I] (g : FrameMass w b)
    (h : TestPartition f) (c : CoversDiscarded bad B f) (t : ∀ x, w x ≤ ρ)
    (a : ∀ i, ((B i).card : ℝ)*ρ ≤ 1/4) :
    7/8 ≤ outsidePairs bad (pairMinor (boxWeight f w) (boxOverlap f b)) := by
  apply MagneticRows.separated (g.coarse h ?_)
  intro i
  have e := sum_le_card_nsmul (B i) w ρ (fun x _ => t x)
  rw [nsmul_eq_mul] at e
  exact (h.window c g.positive i).trans (e.trans (a i))

#print axioms XuGap.TestPartition.window
#print axioms XuGap.FrameMass.windows
end XuGap
