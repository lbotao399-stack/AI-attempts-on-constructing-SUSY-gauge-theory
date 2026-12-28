import ModeEval

/-!
# A position-weighted point estimate with constants independent of the period and terminal width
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

theorem mean_mode (v : FlatGrid n) : ‖mode 0 v‖ ≤ (n:ℝ)^2*‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←pow_mul,show 2*2=4 by decide,←mode_norm]
  exact single_le_sum (f:=fun k => ‖mode k v‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem apply_modes (G : FlatSite n → SpinOp) (v : FlatGrid n)
    {a : ℝ} (p : 0 ≤ a) (h : ∑ k, ‖G k‖^2 ≤ a^2) :
    ‖∑ k, G k (mode k v)‖ ≤ a*((n:ℝ)^2*‖v‖) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => (G k).le_opNorm (mode k v)).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖G k‖) (fun k => ‖mode k v‖)).trans ?_
  rw [mode_norm,mul_pow,mul_pow,←pow_mul]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem apply_centers (m : ℕ) (b : FlatGrid n) :
    ‖∑ i : Fin 4, ∑ k, centeredGreen m i k (mode k b)‖ ≤
      24*greenPrice*(n:ℝ)^3*‖b‖ := by
  have p := greenPrice_pos
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    apply_modes (centeredGreen m i) b (by positivity) (center_squares m n i)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem mode_point (m : ℕ) (v e b : FlatGrid n) (eq : fullWord (flatSteps n) m v = e+radialTerm b) :
    ‖v 0‖ ≤ (n:ℝ)⁻¹^2*‖v‖ + 3*rootGradient*‖e‖ + 24*greenPrice*(n:ℝ)⁻¹*‖b‖ := by
  have r := rootGradient_pos
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ (pow_pos hn 4)
  rw [←Complex.norm_natCast n,←norm_pow,←norm_smul,center_eval m v e b eq]
  simp only [norm_pow,Complex.norm_natCast]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (mean_mode v) (apply_modes (green m) e (by positivity) (green_squares m n))))
    (apply_centers m b))).trans_eq ?_
  field_simp
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mean_mode
#print axioms XuGap.MagneticGrid.apply_modes
#print axioms XuGap.MagneticGrid.apply_centers
#print axioms XuGap.MagneticGrid.mode_point
