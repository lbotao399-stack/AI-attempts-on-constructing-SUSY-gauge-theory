import ActualFrameExpScalarAndChord432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators

def actualOldSkewColorVector432 (u:SU2):Fin 3→ℝ:=
  fun c=>colorCoeff (fundamental u) c

def actualOldSkewRadius432 (u:SU2):ℝ:=
  Real.sqrt (∑c:Fin 3,(actualOldSkewColorVector432 u c)^2)

/-- Unique real small principal log coordinates when ReTr u>0.
The canonical removable quotient is analytic in the squared skew
radius in the actual strict chart. The value at r=0 is chosen
literally; no derivative of the if branch is taken. -/
def actualOldSmallLog432 (u:SU2):Fin 3→ℝ:=
  let r:=actualOldSkewRadius432 u
  let f:=if r=0 then 1 else Real.arcsin r/r
  fun c=>f*actualOldSkewColorVector432 u c

end Step17Source.Occupied.Marked

