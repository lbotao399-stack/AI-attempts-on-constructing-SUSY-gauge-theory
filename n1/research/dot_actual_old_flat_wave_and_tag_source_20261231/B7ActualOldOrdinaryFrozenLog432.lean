import B7ActualOldOrdinaryNativeWindows432
import ActualFrameExpScalarAndChord432
import OriginalActualRepairCompactAngle851
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Literal original (10.16) frozen logarithm on actual ordinary
copied Ubar and genuine raw frozen UF. The small chart uses true
SU2 skew color coefficients; at identity the quotient has its
removable value 1. The profile is compact-supported strictly
inside the chart by the original c_frozen*t choice. This definition
does not authorize differentiation at a hard chart boundary.
Source only. -/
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

/-- Original smooth clipped frozen log (10.16), at actual UF*Ubar^-1.
The genuine original dchart is strictly between 0 and 1 (hence
ReTr u/2>0 on the chosen chart). The boundary chord<dchart must lie outside
support of χ(|a|²/(cfrozen*t)²), with an open margin, as prescribed
by the original smooth extension. This guarantees the local
smoothness, not an arbitrary function χ or global log. -/
def actualOldFrozenLogProfile432 (u:SU2)(dchart cfrozen t:ℝ)(χ:ℝ→ℝ)(c:Fin 3):ℝ:=
  if chord u<dchart then
    let a:=actualOldSmallLog432 u
    a c*χ ((∑d:Fin 3,(a d)^2)/(cfrozen*t)^2)
  else 0

variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualOldRawFrozenLogVec432 (Ubar UF:Config N.val)
    (dchart cfrozen t:ℝ)(χ:ℝ→ℝ)(q:ActualOldOrdinaryNativeCol432 N):ℝ:=
  actualOldFrozenLogProfile432 (UF q.1*(Ubar q.1)⁻¹) dchart cfrozen t χ q.2

end Step17Source.Occupied.Marked
