import BoundaryWords.PairScale

/-! A common radius above one costs at most one exponential of the radius excess times the number of remaining pairs. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {r B : ℝ}
variable [NeZero N]

theorem undo_scale (h : 0 < r) (M X : Kernel N) (w : Fin k → Fin N) :
    rowsEval M X w = (r : ℂ)^((N-k)/2) * rowsEval ((r : ℂ)⁻¹ • M) X w := by
  rw [← rows_scale,smul_inv_smul₀ (by exact_mod_cast h.ne')]

theorem rows_radius (h : 1 ≤ r) (s : Skew M) (a : ‖M‖ ≤ r) (t : Skew D) (b : ‖D‖ ≤ r)
    (X : Kernel N) (w : Fin k → Fin N) :
    ‖rowsEval M X w - rowsEval D X w‖ ≤
      r^((N-k)/2) * (‖X‖^k * ((((N-k)/2:ℕ):ℝ) * ‖M-D‖)) := by
  have hr : 0 < r := by linarith
  rw [undo_scale hr M,undo_scale hr D,← mul_sub,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr]
  refine mul_le_mul_of_nonneg_left ((rows_lip (skew_scale _ s) (shrink hr a)
    (skew_scale _ t) (shrink hr b) X w).trans ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  rw [← smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)

theorem rows_excess (h : 0 ≤ B) (s : Skew M) (a : ‖M‖ ≤ 1+B)
    (t : Skew D) (b : ‖D‖ ≤ 1) (e : ‖M-D‖ ≤ B) (X : Kernel N) (w : Fin k → Fin N) :
    ‖rowsEval M X w - rowsEval D X w‖ ≤
      Real.exp ((((N-k)/2:ℕ):ℝ)*B) * (‖X‖^k * ((((N-k)/2:ℕ):ℝ) * B)) := by
  have hr : 1 ≤ 1+B := by linarith
  apply (rows_radius hr s a t (b.trans hr) X w).trans
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e
    (by positivity)) (by positivity)) (by positivity) (by positivity)
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp B]) _

#print axioms BoundaryWords.undo_scale
#print axioms BoundaryWords.rows_radius
#print axioms BoundaryWords.rows_excess

end BoundaryWords
end
