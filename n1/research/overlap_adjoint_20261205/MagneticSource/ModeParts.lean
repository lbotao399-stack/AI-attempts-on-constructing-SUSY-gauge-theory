import ModeDual
import ModeSquare

/-!
# Summation by parts for the actual inverse, including zero and winding shifts
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator smoothBandGradient_uniform)
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
variable {n : ℕ} [NeZero n]

theorem shift_operator (G : FlatSite n → SpinOp) (v : FlatSite n → Spin) (u : FlatSite n) :
    ∑ k, G k (v (k+u)) = ∑ k, G (k-u) (v k) := by
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ ?_
  intro k
  simp

theorem shift_other (G : FlatSite n → SpinOp) (v : FlatSite n → Spin) (u : FlatSite n) :
    ∑ k, G k (v (k-u)) = ∑ k, G (k+u) (v k) := by
  simpa only [sub_eq_add_neg,neg_neg] using shift_operator G v (-u)

theorem parts_axis (G : FlatSite n → SpinOp) (v : FlatSite n → Spin) (u : FlatSite n) :
    ∑ k, G k ((v k-v (k+u))+(v k-v (k-u))) =
      ∑ k, ((G k-G (k+u))+(G k-G (k-u))) (v k) := by
  simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    sum_add_distrib,sum_sub_distrib]
  rw [shift_operator G v u,shift_other G v u,add_comm]

theorem mode_parts (m : ℕ) (b : FlatGrid n) :
    (∑ k, green m k (mode k (radialTerm b))) =
      ∑ i : Fin 4, ∑ k, centeredGreen m i k (mode k b) := by
  simp_rw [radial_mode,map_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => parts_axis (green m) (fun k => mode k b) (coordinateStep i))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.shift_operator
#print axioms XuGap.MagneticGrid.shift_other
#print axioms XuGap.MagneticGrid.parts_axis
#print axioms XuGap.MagneticGrid.mode_parts
