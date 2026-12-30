import PairObserver.Legs
import PairObserver.Positive

/-! The inverse-row budget for a common reading controls both centered endpoints. Use the original charge and mass. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
open XuGap.ActualU2AdmittedSkew
include ha hm

/-- Matrix form of the raw skew step in PositiveHistory.raw_skew. -/
theorem raw_transpose :
    ((massive U m)⁻¹ * (-charge))ᵀ = -((massive U m)⁻¹ * (-charge)) := by
  let Q := (massive U m)⁻¹ * (-charge)
  let A := majoranaMatrix U m
  have a : Q * A = 1 := by
    unfold Q A majoranaMatrix
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (massive U m)⁻¹,charge_inverse,Matrix.mul_one]
    exact (inverse_two_sided _ (massive_unit β U m ha hm)).1
  have b := congrArg Matrix.transpose (mul_eq_one_comm.mp a)
  have d : Aᵀ = -A := actual_majorana_skew β U ha m
  rw [transpose_mul,d,Matrix.mul_neg,transpose_one,neg_eq_iff_eq_neg] at b
  change Qᵀ = -Q
  calc
    _ = Qᵀ * (A * Q) := by rw [mul_eq_one_comm.mp a,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,b, Matrix.neg_mul, Matrix.one_mul]

theorem right_raw (u : Slot n → ℂ) :
    ‖act (massive U m)⁻¹ (output u)‖ = rowSize (u ᵥ* (massive U m)⁻¹) := by
  rw [output,← compose]
  let Q := (massive U m)⁻¹ * (-charge)
  have t : Q *ᵥ u = -(u ᵥ* Q) := by
    rw [← Matrix.vecMul_transpose,show Qᵀ = -Q from raw_transpose ha hm,Matrix.vecMul_neg]
  have r : act Q (embed u) = -embed (u ᵥ* Q) := by
    apply PiLp.ext
    intro i
    exact congrFun t i
  rw [r,norm_neg,embed_norm,← size_charge (u ᵥ* (massive U m)⁻¹),vecMul_vecMul]

theorem left_center (u : Slot n → ℂ) :
    ‖act (centered U m)ᴴ (input u)‖ ≤ rowSize (u ᵥ* (massive U m)⁻¹) := by
  rw [← center_exchange β m U ha hm,conjTranspose_mul,compose]
  refine (acting _ _).trans ?_
  rw [l2_opNorm_conjTranspose,act_input,input_norm]
  exact mul_le_of_le_one_left (XuGap.PositiveHistory.size_nonneg _) (circle _ (fine_circle ha)).2

theorem right_center (u : Slot n → ℂ) :
    ‖act (centered U m) (output u)‖ ≤ rowSize (u ᵥ* (massive U m)⁻¹) := by
  rw [centered,compose]
  refine (acting _ _).trans ?_
  rw [right_raw ha hm]
  exact mul_le_of_le_one_left (XuGap.PositiveHistory.size_nonneg _) (circle _ (fine_circle ha)).2

#print axioms PairObserver.raw_transpose
#print axioms PairObserver.right_raw
#print axioms PairObserver.left_center
#print axioms PairObserver.right_center

end PairObserver
end
