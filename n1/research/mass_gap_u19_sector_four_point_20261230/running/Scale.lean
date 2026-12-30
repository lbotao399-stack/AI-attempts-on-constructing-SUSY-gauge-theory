import LatticeGap.Nonfree
import SectorRunning.Polarization

/-! Weights for the two gluino masses and the four axial bilinears. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 145000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

def diag (d : ℝ) : Six → ℂ :=
  ![(Real.log (1/d) : ℂ), (Real.log (1/d) : ℂ), 1, 1, 1, 1]

def factor (d : ℝ) (i : Six) : ℂ := (d:ℂ) ^ 3 * diag d i

def normalize (d : ℝ) (A : Mat) : Mat :=
  (d : ℂ)^6 • (logFactor d * A * logFactor d)

theorem normalize_apply (d : ℝ) (A : Mat) (i j : Six) :
    normalize d A i j = factor d i * factor d j * A i j := by
  change ((d:ℂ)^6 • (Matrix.diagonal (diag d) * A * Matrix.diagonal (diag d))) i j = _
  rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  unfold factor
  ring

theorem factor_real (d : ℝ) (i : Six) : conj (factor d i) = factor d i := by
  fin_cases i <;> simp [factor,diag]

theorem mass_factor {d : ℕ → ℝ} (h : Tendsto d atTop (𝓝[>] 0)) :
    Tendsto (fun n => (d n:ℂ)^3 * ↑(Real.log (1/d n))) atTop (𝓝 0) := by
  have hp := (tendsto_log_mul_rpow_nhdsGT_zero (r := (↑(3:ℕ) : ℝ)) (by norm_num)).comp h
  have hl : Tendsto (fun n => Real.log (d n) * d n^3) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using hp
  have hc := (continuous_ofReal.tendsto _).comp hl.neg
  simpa [Function.comp_def, one_div,Real.log_inv,ofReal_pow,mul_comm] using hc

theorem factor_zero {d : ℕ → ℝ} (h : Tendsto d atTop (𝓝[>] 0)) (i : Six) :
    Tendsto (fun n => factor (d n) i) atTop (𝓝 0) := by
  have hr : Tendsto d atTop (𝓝 0) := h.mono_right nhdsWithin_le_nhds
  have hu : Tendsto (fun n => (d n:ℂ)^3) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero,zero_pow (by decide : 3 ≠ 0)] using
      ((continuous_ofReal.tendsto _).comp hr).pow 3
  fin_cases i
  · exact mass_factor h
  · exact mass_factor h
  all_goals
    change Tendsto (fun n => (d n:ℂ)^3 * 1) atTop (𝓝 0)
    simpa only [mul_one] using hu

#print axioms SectorRunning.diag
#print axioms SectorRunning.factor
#print axioms SectorRunning.normalize
#print axioms SectorRunning.normalize_apply
#print axioms SectorRunning.factor_real
#print axioms SectorRunning.mass_factor
#print axioms SectorRunning.factor_zero

end SectorRunning
end
