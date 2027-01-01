import TargetMagneticSupport.Ratio

/-! An explicit lower bound for any real coupling with no assumed magnetic reference reading. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open TargetVacuumContinuation
variable {N : ℕ+} {c : SU2 → ℝ}

theorem anchor (N : ℕ+) (hc : IsCutoff c) (β : ℝ) :
    Real.exp (β * middle (N*2) - |β| * width (N*2)) * partitionP N c 0 ≤
      partitionP N c β := by
  have q := (abs_le.mp (slope true N hc β 0)).1
  simp only [pressure, if_true,sub_zero] at q
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (origin N hc)) (strict N hc β)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (origin N hc).ne',Real.log_exp]
  linarith

theorem probe (N : ℕ+) (hc : IsCutoff c) (β x u : ℝ) :
    Real.log (Real.exp (-u) * partitionA N c β) - cost N c x -
      |β-x| * (2 * width (N*2)) ≤ Real.log (Real.exp (-u) * partitionP N c β) := by
  rw [same_factor N hc]
  linarith [(abs_le.mp (change_cost N hc β x)).2]

theorem interval (N : ℕ+) (hc : IsCutoff c) (L U : ℝ) :
    ∃ r > 0, ∀ β u : ℝ, |β| ≤ L → u ≤ U →
      r ≤ Real.exp (-u) * partitionP N c β := by
  refine ⟨Real.exp (-U) * (Real.exp (-(L * |middle (N*2)|) - L*width (N*2)) *
    partitionP N c 0), mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (origin N hc)), ?_⟩
  intro β u a b
  refine mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg b)) ?_
    (mul_pos (Real.exp_pos _) (origin N hc)).le (Real.exp_pos _).le
  refine le_trans ?_ (anchor N hc β)
  apply mul_le_mul_of_nonneg_right _ (origin N hc).le
  rw [Real.exp_le_exp]
  exact sub_le_sub ((neg_le_neg (mul_le_mul_of_nonneg_right a (abs_nonneg (middle (N*2))))).trans
    (by rw [← abs_mul]; exact neg_abs_le _)) (mul_le_mul_of_nonneg_right a (width_pos _).le)

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.anchor
#print axioms TargetMagneticSupport.probe
#print axioms TargetMagneticSupport.interval
