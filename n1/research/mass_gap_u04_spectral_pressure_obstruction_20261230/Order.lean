import SoftRank.NativeLift
import XuGap.WardGramPencil

/-! Passing to the actual ordered Majorana coordinates leaves the affine energy unchanged. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram

theorem massive_order (U : Config n) (m : ℝ) :
    (kernel U m)ᴴ * kernel U m =
      orderedMatrix (star (massive U m) * massive U m) := by
  change orderedMatrix (star (majoranaMatrix U m)) * orderedMatrix (majoranaMatrix U m) = _
  rw [← order_mul,majoranaMatrix,Matrix.star_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc (star charge),charge_isometry,Matrix.one_mul]

omit [NeZero n]
theorem order_power (A : Op n) (p : ℕ) :
    (orderedMatrix A)^p = orderedMatrix (A^p) := by
  induction p with
  | zero => rw [pow_zero,pow_zero,order_identity]
  | succ p ih => rw [pow_succ,ih,← order_mul,pow_succ]

theorem order_trace (A : Op n) : (orderedMatrix A).trace = A.trace := by
  unfold Matrix.trace
  exact Equiv.sum_comp (slotOrder n).symm (fun i => A i i)

theorem ordered_inv (A B : Op n) (h : A*B = 1) :
    (orderedMatrix A)⁻¹ = orderedMatrix B := by
  apply Matrix.inv_eq_right_inv
  rw [← order_mul,h,order_identity]

#print axioms SoftRank.massive_order
#print axioms SoftRank.order_power
#print axioms SoftRank.order_trace
#print axioms SoftRank.ordered_inv

end SoftRank
end
