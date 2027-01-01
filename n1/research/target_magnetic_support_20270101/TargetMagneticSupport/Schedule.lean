import TargetMagneticSupport.Anchor
import TargetReconstruction.Statements.EnergyFamily

/-! The unmodified schedule functions and their ratio. No estimates on the schedule are used. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open TargetVacuumContinuation TargetReconstruction.Energy Set
variable (P : Schedules)

theorem fp (l i j : ℕ) {y : ℝ} (hy : y ∈ Icc P.lo P.hi) :
    0 < (P.FP l i j y).re := by
  rw [P.FP_eq l i j y hy,Complex.ofReal_re]
  exact mul_pos (Real.exp_pos _) (strict _ P.cutoff _)

theorem q_pos (l i j : ℕ) (x : ℝ) : 0 < (P.family.slice l).q i j x :=
  div_pos (strict _ P.cutoff _) (partitionA_pos _ P.cutoff _)

theorem q_read (l i j : ℕ) {y : ℝ} (hy : y ∈ Icc P.lo P.hi) :
    (P.FP l i j y).re / (P.F l i j y).re =
    (P.family.slice l).q i j (P.b l i j y).re := by
  rw [P.FP_eq l i j y hy,P.F_eq l i j y hy,Complex.ofReal_re,Complex.ofReal_re,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem relative (l i j : ℕ) {y : ℝ} (hy : y ∈ Icc P.lo P.hi) (x : ℝ) :
    Real.log (P.F l i j y).re - cost (P.n l i j) P.c x -
      |(P.b l i j y).re-x| * (2 * width (P.n l i j*2)) ≤ Real.log (P.FP l i j y).re := by
  rw [P.FP_eq l i j y hy,P.F_eq l i j y hy,Complex.ofReal_re,Complex.ofReal_re]
  exact probe _ P.cutoff _ _ _

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.fp
#print axioms TargetMagneticSupport.q_pos
#print axioms TargetMagneticSupport.q_read
#print axioms TargetMagneticSupport.relative
