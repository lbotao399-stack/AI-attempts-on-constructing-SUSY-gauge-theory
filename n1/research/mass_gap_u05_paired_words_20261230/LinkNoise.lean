import PairedWords.History
import TwistedVacuum.Haar

/-! The conditional link noise is built from the defining two-dimensional SU(2) trace and the same normalized Haar measure. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU1GaugeAdmissionU01 TwistedVacuum
variable {n : ℕ} {β γ κ : ℝ}

def noisePrice (g : SU2) := 1 - traceReal (fundamental g)/2

theorem noise_bounds (g : SU2) : 0 ≤ noisePrice g ∧ noisePrice g ≤ 2 := by
  have h : -2 ≤ traceReal (fundamental g) := by
    unfold traceReal Matrix.trace
    simp only [Fin.sum_univ_two,Complex.add_re]
    change -2 ≤ (fundamental g 0 0).re + (fundamental g 1 1).re
    have b (j : Fin 2) : -1 ≤ (fundamental g j j).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans
        (XuGap.ActualSU2HaarU01.unitary_entry_norm g.val j j))).1
    linarith [b 0,b 1]
  unfold noisePrice
  constructor <;> linarith [fundamental_trace_le g]

theorem price_cont : Continuous noisePrice :=
  continuous_const.sub ((traceReal_continuous.comp fundamental_continuous).div_const _)

def kernelWeight (b₁ : ℝ) (g : SU2) := Real.exp (-b₁ * noisePrice g)

theorem kernel_cont (b₁ : ℝ) : Continuous (kernelWeight b₁) :=
  (continuous_const.mul price_cont).rexp

def noiseNormal (b₁ : ℝ) := ∫ g, kernelWeight b₁ g ∂gaugeHaar

theorem normal_lower (b₁ : ℝ) : Real.exp (-2 * |b₁|) ≤ noiseNormal b₁ := by
  have lb (g : SU2) : Real.exp (-2 * |b₁|) ≤ kernelWeight b₁ g := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (le_abs_self b₁) (noise_bounds g).1
    linarith [mul_le_mul_of_nonneg_left (noise_bounds g).2 (abs_nonneg b₁)]
  have hi := (kernel_cont b₁).integrable_of_hasCompactSupport (μ := gaugeHaar)
    (HasCompactSupport.of_compactSpace _)
  simpa [noiseNormal] using integral_mono (integrable_const _) hi lb

theorem normal_pos (b₁ : ℝ) : 0 < noiseNormal b₁ :=
  (Real.exp_pos _).trans_le (normal_lower _)

#print axioms PairedWords.noisePrice
#print axioms PairedWords.noise_bounds
#print axioms PairedWords.price_cont
#print axioms PairedWords.kernelWeight
#print axioms PairedWords.kernel_cont
#print axioms PairedWords.noiseNormal
#print axioms PairedWords.normal_lower
#print axioms PairedWords.normal_pos

end PairedWords
end
