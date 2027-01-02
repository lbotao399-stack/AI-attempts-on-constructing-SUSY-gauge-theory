import SelectedSector.FitBoundary

/-! Vanishing sea mass (1), with both ceilings, on one plateau.
The bound keeps the actual exponent. It can be used before choosing
a representative cutoff from the recurring depth class. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


theorem Mesh.v_lower (M : Mesh) : (M.N:ℝ) ^ (M.θ/2) ≤ M.v := by
  rw [show M.θ/2 = M.θ*(1/2) by ring,Real.rpow_mul (by positivity),← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt (Nat.le_ceil _)).trans (Nat.le_ceil _)

theorem Mesh.rho_bound (M : Mesh) :
    M.rho ≤ Real.exp (-Real.log 2 * (M.N:ℝ)^(M.θ/2)) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by exact_mod_cast M.ratio : (2:ℝ) ≤ M.L) M.v
  unfold Mesh.rho
  calc
    _ ≤ ((2:ℝ)^M.v)⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le (by positivity) h) (by positivity)).mpr h
    _ = Real.exp (-Real.log 2 * M.v) := by
      rw [neg_mul,Real.exp_neg,mul_comm,← Real.log_pow,Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left M.v_lower (neg_nonpos.mpr (Real.log_nonneg (by norm_num))))

theorem residual_power_limit (θ : ℝ) (hθ : 0 < θ) (k : ℕ) :
    Tendsto (fun n : ℕ => Real.exp (-Real.log 2 * (n:ℝ)^(θ/2)) * (n:ℝ)^k)
      atTop (𝓝 0) := by
  have h : 0 < θ/2 := by positivity
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k:ℝ)/(θ/2))
    (Real.log 2) (Real.log_pos (by norm_num))).comp
    ((tendsto_rpow_atTop h).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_mul (by positivity),mul_div_cancel₀ _ h.ne',Real.rpow_natCast,mul_comm]

#print axioms XuGap.SelectedSector.Mesh.v_lower
#print axioms XuGap.SelectedSector.Mesh.rho_bound
#print axioms XuGap.SelectedSector.residual_power_limit
end XuGap.SelectedSector
