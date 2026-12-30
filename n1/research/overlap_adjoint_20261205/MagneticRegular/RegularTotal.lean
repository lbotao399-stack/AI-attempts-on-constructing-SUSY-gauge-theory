import RegularTransport

/-!
# Each compactly supported first derivative integrates to zero
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}

theorem compact_derivative (v : Vec) {g : Vec → ℂ}
    (h : ContDiff ℝ ∞ g) (b : HasCompactSupport g) :
    Integrable (fun x => fderiv ℝ g x v) ∧ (∫ x, fderiv ℝ g x v) = 0 := by
  have c : ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) :=
    (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have d : Integrable (fun x => fderiv ℝ g x v) :=
    c.continuous.integrable_of_hasCompactSupport (b.fderiv_apply ℝ v)
  have k : Integrable g := h.continuous.integrable_of_hasCompactSupport b
  have t := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ : Vec => (1:ℂ)) (g:=g) (v:=v)
    (by simp) (by simpa using d) (by simpa using k) (differentiable_const 1)
    (h.differentiable (by simp))
  exact ⟨d,by simpa using t⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.compact_derivative
