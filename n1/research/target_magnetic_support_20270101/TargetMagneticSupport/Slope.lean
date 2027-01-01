import TargetMagneticSupport.Tilt

/-! Bounds with the active trace range. The large common linear term cancels between the two ensembles. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open TargetVacuumContinuation
variable {N : ℕ+} {c : SU2 → ℝ}

def pressure (p : Bool) (N : ℕ+) (c : SU2 → ℝ) (x : ℝ) :=
  Real.log (if p then partitionP N c x else partitionA N c x)

theorem real_pos (p : Bool) (N : ℕ+) (hc : IsCutoff c) (x : ℝ) :
    0 < (reduced p N c x).re ∧
    Real.log (reduced p N c x).re = pressure p N c x - x * middle (N*2) := by
  have h : 0 < if p then partitionP N c x else partitionA N c x := by
    cases p
    · exact partitionA_pos N hc x
    · exact strict N hc x
  rw [real_reduced p N hc,Complex.ofReal_re]
  refine ⟨mul_pos (Real.exp_pos _) h,?_⟩
  rw [Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp,pressure]
  ring

theorem slope (p : Bool) (N : ℕ+) (hc : IsCutoff c) (x y : ℝ) :
    |pressure p N c x - pressure p N c y - (x-y) * middle (N*2)| ≤
      |x-y| * width (N*2) := by
  have e (a b : ℝ) :
      (pressure p N c a - a * middle (N*2)) - (pressure p N c b - b * middle (N*2)) ≤
      |a-b| * width (N*2) := by
    rw [← (real_pos p N hc a).2, ← (real_pos p N hc b).2]
    exact log_compare (centered_cont p).measurable (centered_le p)
      (amplitude_integrable N p hc) (amplitude_nonneg p hc) _ _
      (real_pos p N hc a).1 (real_pos p N hc b).1
  obtain ⟨a,b⟩ := And.intro (e x y) (e y x)
  rw [abs_sub_comm y x] at b
  rw [abs_le]
  constructor <;> linarith

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.pressure
#print axioms TargetMagneticSupport.real_pos
#print axioms TargetMagneticSupport.slope
