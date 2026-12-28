import XuGap.MagneticCircle

/-!
# An L² lower bound using two full periods

The negative axis can depend on colour. Sum the two squared period
differences before comparing with the spinor norm.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n]

local notation "opM" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

def windingLoss (n : ℕ) [NeZero n] (i : Fin 4) : CBlock (FullSlot n) :=
  1 - magneticShift (magneticBox n) i ^ n

theorem negative_winding (v : FullSlot n → ℂ) (s : ChiralPair) (x : BoxSite n) (a : Fin 3) :
    ‖(windingLoss n (negativeAxis a) *ᵥ v) (s,x,a)‖ ^ 2 = 4 * ‖v (s,x,a)‖ ^ 2 := by
  rw [windingLoss, sub_mulVec, one_mulVec, Pi.sub_apply, magneticPeriod_negative, sub_neg_eq_add,
    ← two_mul, norm_mul, Complex.norm_ofNat]
  ring

theorem winding_point (v : FullSlot n → ℂ) (p : FullSlot n) :
    4 * ‖v p‖ ^ 2 ≤
    ‖(windingLoss n 0 *ᵥ v) p‖ ^ 2 + ‖(windingLoss n 1 *ᵥ v) p‖ ^ 2 := by
  rcases p with ⟨s,x,a⟩
  rw [← negative_winding]
  unfold negativeAxis
  split
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

theorem magneticWinding (v : SpinSpace (FullSlot n)) :
    4 * ‖v‖ ^ 2 ≤
      ‖opM (windingLoss n 0) v‖ ^ 2 +
      ‖opM (windingLoss n 1) v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _ => winding_point (WithLp.equiv 2 (FullSlot n → ℂ) v) p)

end XuGap

#print axioms XuGap.negative_winding
#print axioms XuGap.winding_point
#print axioms XuGap.magneticWinding
