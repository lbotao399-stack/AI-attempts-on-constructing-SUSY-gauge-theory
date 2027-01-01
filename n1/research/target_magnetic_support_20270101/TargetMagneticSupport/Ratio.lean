import TargetMagneticSupport.Slope

/-! The full linear term cancels in the relative pressure. This uses the original denominator at each coupling. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open TargetVacuumContinuation
variable {N : ℕ+} {c : SU2 → ℝ}

def cost (N : ℕ+) (c : SU2 → ℝ) (x : ℝ) := Real.log (partitionA N c x / partitionP N c x)

theorem cost_eq (N : ℕ+) (hc : IsCutoff c) (x : ℝ) :
    cost N c x = pressure false N c x - pressure true N c x :=
  Real.log_div (partitionA_pos N hc x).ne' (strict N hc x).ne'

theorem change_cost (N : ℕ+) (hc : IsCutoff c) (x y : ℝ) :
    |cost N c x - cost N c y| ≤ |x-y| * (2 * width (N*2)) := by
  have a := abs_le.mp (slope false N hc x y)
  have p := abs_le.mp (slope true N hc x y)
  rw [cost_eq N hc x,cost_eq N hc y,abs_le]
  constructor <;> linarith

theorem same_factor (N : ℕ+) (hc : IsCutoff c) (x t : ℝ) :
    Real.log (Real.exp (-t) * partitionP N c x) =
      Real.log (Real.exp (-t) * partitionA N c x) - cost N c x := by
  rw [Real.log_mul (Real.exp_pos _).ne' (strict N hc x).ne',
      Real.log_mul (Real.exp_pos _).ne' (partitionA_pos N hc x).ne',
      cost,Real.log_div (partitionA_pos N hc x).ne' (strict N hc x).ne']
  ring

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.cost
#print axioms TargetMagneticSupport.cost_eq
#print axioms TargetMagneticSupport.change_cost
#print axioms TargetMagneticSupport.same_factor
