import RimClaim

/-!
# Factoring out the sharp exponential rate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem factor (ν : Measure ℝ) (e t : ℝ) :
    read ν e t = Real.exp (t * e) * ∫ u, Real.exp (-(t*u)) ∂ν := by
  rw [read,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

#print axioms GoT.SlowEdge.factor
end GoT.SlowEdge
