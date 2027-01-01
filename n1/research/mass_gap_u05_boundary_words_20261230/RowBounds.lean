import BoundaryWords.Rotation

/-! Contraction and replacement estimates with arbitrary row sources, including singular, repeated and overfilled lists. -/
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

theorem rows_zero (h : ¬ k ≤ N) (M X : Kernel N) (w : Fin k → Fin N) :
    rowsEval M X w = 0 := by simp [rowsEval,orderedWord,NeZero.ne N,h]

theorem rows_bound (s : Skew M) (a : ‖M‖ ≤ 1) (X : Kernel N) (w : Fin k → Fin N) :
    ‖rowsEval M X w‖ ≤ ‖X‖^k := by
  by_cases h : k ≤ N
  · obtain ⟨T,c,u,f,e⟩ := reduce_rows X w h
    have g := congrArg (fun x : ℂ => ‖x‖) (e M)
    simp only [norm_mul,unit_det_norm u,one_mul] at g
    rw [g]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (minor_bound (rotate_skew s T) ((rotated_bound u M).trans a) _)).trans f
  · rw [rows_zero h,norm_zero]
    positivity

theorem rows_lip (s : Skew M) (a : ‖M‖ ≤ 1) (t : Skew D) (b : ‖D‖ ≤ 1)
    (X : Kernel N) (w : Fin k → Fin N) :
    ‖rowsEval M X w - rowsEval D X w‖ ≤ ‖X‖^k * ((((N-k)/2:ℕ):ℝ) * ‖M-D‖) := by
  by_cases h : k ≤ N
  · obtain ⟨T,c,u,f,e⟩ := reduce_rows X w h
    have z : T.det * (rowsEval M X w - rowsEval D X w) =
        c * (value (Tᵀ*M*T) (front h) - value (Tᵀ*D*T) (front h)) := by
      rw [mul_sub,e,e,mul_sub]
    have g := congrArg (fun x : ℂ => ‖x‖) z
    simp only [norm_mul,unit_det_norm u,one_mul] at g
    have d : ‖Tᵀ*M*T - Tᵀ*D*T‖ ≤ ‖M-D‖ := by
      simpa only [mul_sub,sub_mul] using rotated_bound u (M-D)
    rw [g]
    exact mul_le_mul f ((minor_lipschitz (rotate_skew s T) ((rotated_bound u M).trans a)
      (rotate_skew t T) ((rotated_bound u D).trans b) _).trans
        (mul_le_mul_of_nonneg_left d (by positivity))) (norm_nonneg _) (by positivity)
  · rw [rows_zero h,rows_zero h,sub_self,norm_zero]
    positivity

#print axioms BoundaryWords.rows_zero
#print axioms BoundaryWords.rows_bound
#print axioms BoundaryWords.rows_lip

end BoundaryWords
end
