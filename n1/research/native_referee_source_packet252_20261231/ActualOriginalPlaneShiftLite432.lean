import Mathlib.Tactic
namespace ActualOriginalPlaneLite432
theorem actualOddPlaneShift (a a0 : ℝ) (r : ℕ)
    (h : a0 = ((2*r+1 : ℕ):ℝ)*a) :
    -a0/2+(r:ℝ)*a = -a/2 := by
  push_cast at h
  rw [h]
  ring

end ActualOriginalPlaneLite432
#print axioms ActualOriginalPlaneLite432.actualOddPlaneShift
