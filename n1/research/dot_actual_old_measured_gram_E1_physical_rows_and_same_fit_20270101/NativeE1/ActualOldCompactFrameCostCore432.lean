import OriginalActualRepairPathCompatibility851

/-! Exact literal compact pair and total cost declarations split
from OriginalActualFrameRowMinimizer851. Full module must import
this core rather than redeclare; no new objective. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][DecidableEq I][Fintype J]
def pairCost (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i j:I):ℝ:=
  ∑ o,w o*chord (h i*W i j o*(h j)⁻¹)^2

def totalCost (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2):ℝ:=∑ i,∑ j,pairCost W w h i j
end
end XuGap.ActualFrameRowMinimizer851
