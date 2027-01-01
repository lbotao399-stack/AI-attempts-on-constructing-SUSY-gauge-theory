import BoundaryWords.Diagonal

/-! One frame for a row list and every tested skew form, with no factorial in the source degree. -/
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

theorem lead_bound (u : star T*T = 1) (X : Kernel N) (w : Fin k → Fin N) (h : k ≤ N) :
    ‖lead (X*T) w h‖ ≤ ‖X‖^k := by
  rw [lead,norm_prod]
  calc
    _ ≤ ∏ _i : Fin k, ‖X‖ := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => (entry_le _ _ _).trans (unit_mul_bound u X))
    _ = _ := by simp

omit [NeZero N] in
theorem rows_rotate (M X T : Kernel N) (w : Fin k → Fin N) :
    T.det * rowsEval M X w = rowsEval (Tᵀ*M*T) (X*T) w := by
  exact (XuGap.ActualU2SourceRank.orderedWord_all_rank_congr N k M T (fun a => X (w a))).symm

theorem reduce_rows (X : Kernel N) (w : Fin k → Fin N) (h : k ≤ N) :
    ∃ (T : Kernel N) (c : ℂ), star T*T = 1 ∧ ‖c‖ ≤ ‖X‖^k ∧
      ∀ M : Kernel N, T.det * rowsEval M X w = c * value (Tᵀ*M*T) (front h) := by
  obtain ⟨T,u,g⟩ := make_triangle X w h
  refine ⟨T,lead (X*T) w h,u,lead_bound u X w h,fun M => ?_⟩
  rw [rows_rotate,triangle_eval h g]

#print axioms BoundaryWords.lead_bound
#print axioms BoundaryWords.rows_rotate
#print axioms BoundaryWords.reduce_rows

end BoundaryWords
end
