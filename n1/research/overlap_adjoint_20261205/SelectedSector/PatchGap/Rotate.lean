import PatchGap.Ends
import PatchGap.Direct

/-! Transport the derivative itself back from the fixed local gauge. Each input direction transforms at its own starting point, the output at the plaquette base. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualU1GaugeAdmissionU01 Matrix

variable [NeZero n] (g : Site n → SU2) (V : Config n) (z : Coordinate n)

open ActualNativeLocalGapRow851 ActualNativeAdditiveAxialCurl851

theorem derivative_rotate (p : CurlRead n) (c : Fin 3) :
    ∑ i, rot (g p.1) c i * dCurv V p i z =
    ∑ j, rot (g z.1.1) j z.2 * dCurv (gauge g V) p c (z.1,j) := by
  have h := congrArg (coord c) (path_gauge g V z (square_closed p)).2.symm
  rw [wrap_read,map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  exact h

omit [NeZero n] in
theorem back (x : Coordinate n) {Q : Cochain n → ℝ} (h : entries Q) :
    component (fun e => rot (g e.1)) x Q z =
      ∑ i, rot (g x.1.1) i x.2 * ∑ j, rot (g z.1.1) j z.2 * Q (spike i (z.1,j)) := by
  have e (i : Fin 3) : spike i (z.1,i) = spike x.2 (z.1,x.2) := by
    funext f
    simp [spike]
  rw [component,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply,Finset.sum_eq_single i]
  · rw [e i]
    ring
  · intro j _ hj
    rw [other_color h z.1 (Ne.symm hj),mul_zero]
  simp

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.derivative_rotate
#print axioms XuGap.PatchGap.back
