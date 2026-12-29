import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A weighted square for the untouched opposite-chirality bilinear.
The first term of Squares (8) stays signed. No inverse vacuum is used. -/

noncomputable section
namespace XuGap.Sprint30

/-- Data on one history. The summation index contains site and colour.
The positive readings use the very same complete output lines. -/
structure Axial (ι : Type*) where
  p : ℝ
  w : ι → ℝ
  left : ι → ℝ
  right : ι → ℝ
  pair : ι → ι → ℝ
  signed : ℝ
  hp : 0 ≤ p
  hw : ∀ i, 0 ≤ w i
  hl : ∀ i, 0 ≤ left i
  hr : ∀ i, 0 ≤ right i
  hj : ∀ i j, 0 ≤ pair i j
  /-- Squares (5) with opposite signs. The last two values are moduli. -/
  cross : ∀ i j, ∃ u v : ℝ, p * pair i j = left i * right j + (u ^ 2 + v ^ 2)

namespace Axial
variable {ι : Type*} [Fintype ι] (s : Axial ι)

def joint : ℝ := ∑ i, ∑ j, s.w i * s.w j * s.pair i j

def diagonal : ℝ := ∑ i, s.w i * Real.sqrt (s.left i * s.right i)

def square : ℝ := s.signed + 2 * s.joint

def energy (C : ℝ) : ℝ := 2 * (s.square + C ^ 2 * s.joint)

theorem joint_nonneg : 0 ≤ s.joint :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (s.hw i) (s.hw j)) (s.hj i j)

/-- Crucially this uses all crossed pairs, even when the original field is
site diagonal. The double sum has the count-four budget of Variation. -/
theorem diagonal_sq : s.diagonal ^ 2 ≤ s.p * s.joint := by
  calc
    s.diagonal ^ 2 ≤ (∑ i, s.w i * s.left i) * ∑ j, s.w j * s.right j := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
        (fun i _ => mul_nonneg (s.hw i) (s.hl i))
        (fun j _ => mul_nonneg (s.hw j) (s.hr j)) ?_
      intro i _
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (s.hl i) (s.hr i))]
      ring
    _ ≤ s.p * s.joint := by
      unfold joint
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨u, v, huv⟩ := s.cross i j
      have h : s.left i * s.right j ≤ s.p * s.pair i j := by
        rw [huv]
        exact le_add_of_nonneg_right (add_nonneg (sq_nonneg u) (sq_nonneg v))
      calc
        _ = (s.w i * s.w j) * (s.left i * s.right j) := by ring
        _ ≤ (s.w i * s.w j) * (s.p * s.pair i j) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (s.hw i) (s.hw j))
        _ = _ := by ring

/-- Input is exactly Squares (9) on the full norm. This strengthening is
valid even on a saturated history with vanishing complete-line reading. -/
theorem weighted_square {C t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ s.square)
    (hs : t ≤ Real.sqrt (s.p * s.square) + C * s.diagonal) :
    t ^ 2 ≤ s.p * s.energy C := by
  have h := mul_le_mul_of_nonneg_left s.diagonal_sq (sq_nonneg C)
  have h0 := Real.sq_sqrt (mul_nonneg s.hp ha)
  have h1 := pow_le_pow_left₀ ht hs 2
  unfold energy
  nlinarith only [h, h0, h1, sq_nonneg (Real.sqrt (s.p * s.square) - C * s.diagonal)]

theorem zero_rank {C t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ s.square)
    (hs : t ≤ Real.sqrt (s.p * s.square) + C * s.diagonal)
    (hz : s.p = 0) : t = 0 := by
  have h := s.weighted_square ht ha hs
  rw [hz, zero_mul] at h
  nlinarith

end Axial
end XuGap.Sprint30

#print axioms XuGap.Sprint30.Axial.joint_nonneg
#print axioms XuGap.Sprint30.Axial.diagonal_sq
#print axioms XuGap.Sprint30.Axial.weighted_square
#print axioms XuGap.Sprint30.Axial.zero_rank
