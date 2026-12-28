import LocalBounds.KernelProduct

/-!
A fixed reciprocal-root factor handles every shell. Its compact
extension is identical to the one used by UniformGradient.undo.
-/
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap FourierTransform
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 5200

variable {v : ℂ} {L : Finset UniformGradient.Chart}

def Compose.rootMultiplier (hv : v ≠ 0) (w : Momentum) : CompactTransfer :=
  undo hv w (UniformGradient.low 1 one_ne_zero)

theorem Compose.undo_product (hv : v ≠ 0) {w : Momentum} (hw : ‖w‖ ≤ 1)
    (f : CompactTransfer) (k : Momentum) :
    (undo hv w f).f k = f.f k * (rootMultiplier hv w).f k := by
  unfold rootMultiplier
  rw [(undo_spec hv hw _).formula,(undo_spec hv hw _).formula]
  simp only [clip,low_symbol,one_smul]
  by_cases hk : ‖k‖ ≤ 1
  · rw [multiplier_plateau _ hk,one_mul,mul_assoc]
  · have h : multiplier ((2:ℝ) • k) = 0 := by
      apply multiplier_outside
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    simp [h]

theorem Compose.undo_cost (hv : v ≠ 0) {w : Momentum} (hw : ‖w‖ ≤ 1)
    (f : CompactTransfer) (e ρ : ℝ) :
    kernelNorm (undo hv w (atScale f e ρ)) ≤ kernelNorm f * kernelNorm (rootMultiplier hv w) := by
  have h := kernel_product_bound _ _ _ (undo_product hv hw (atScale f e ρ))
  unfold atScale at h ⊢
  rw [kernel_dilation] at h
  exact h

theorem Compose.inverse_cost (hv : v ≠ 0) (p : Probe L) (e ρ : ℝ) :
    (∫ x, ‖inverseKernel (inverseAt hv p ρ e).test x‖) ≤
      kernelNorm p.test * kernelNorm (rootMultiplier hv p.w) :=
  undo_cost hv p.unit.le p.test e ρ

#print axioms XuGap.Compose.undo_product
#print axioms XuGap.Compose.undo_cost
#print axioms XuGap.Compose.inverse_cost
end XuGap
