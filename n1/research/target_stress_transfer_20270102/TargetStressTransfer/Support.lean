import TargetStressTransfer.MatrixEntry
import TargetStressTransfer.Orders

/-! Extend low-vector derivative formulas to arbitrary Hilbert vectors by moving the two exact spectral projections. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
def supported (F : ℝ) (A : Op) : Prop := band U F * A * band U F = A

theorem support_change {F : ℝ} {A : Op} (h : supported U F A) (μ : Fin 4) :
    supported U F (changeBy (momentum U F μ) A) := by
  have s : band U F * A * band U F = A := h
  unfold supported changeBy
  rw [mul_sub,sub_mul,← mul_assoc _ _ A,band_momentum,mul_assoc,mul_assoc,← mul_assoc (band U F) A (band U F),s,
    ← mul_assoc _ A,mul_assoc _ (momentum U F μ),← band_momentum,← mul_assoc,s]

theorem restricted {F : ℝ} {A : Op} (h : supported U F A) (v w : H) :
    entry U A v w = entry U A (band U F v) (band U F w) := by
  have t := entry_compressed U F A v w
  rw [show band U F * A * band U F = A from h] at t
  exact t

theorem smooth_entry (sp : U.SpectrumIn forwardCone) {F : ℝ} {A : Op}
    (h : supported U F A) (v w : H) : Differentiable ℝ (entry U A v w) := by
  rw [restricted U h]
  exact entry_diff U (smooth_low U sp (mem U F v)) (smooth_low U sp (mem U F w)) A

theorem derivative (sp : U.SpectrumIn forwardCone) {F : ℝ} {A : Op}
    (h : supported U F A) (v w : H) (x : E4) (μ : Fin 4) :
    fderiv ℝ (entry U A v w) x (axis μ) =
      phase μ * entry U (changeBy (momentum U F μ) A) v w x := by
  rw [restricted U h, restricted U (support_change U h μ)]
  exact entry_deriv U sp (mem U _ _) (mem U _ _) _ _ _

end
end TargetStressTransfer

#print axioms TargetStressTransfer.supported
#print axioms TargetStressTransfer.support_change
#print axioms TargetStressTransfer.restricted
#print axioms TargetStressTransfer.smooth_entry
#print axioms TargetStressTransfer.derivative
