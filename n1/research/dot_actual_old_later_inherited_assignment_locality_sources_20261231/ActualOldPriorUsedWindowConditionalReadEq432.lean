import ActualOldLaterInheritedUsedGaussianRead432
import ActualLemma11LocalWindowCompletion432

/-! Prior selected component read locality for one original
reverse held Gaussian. The full actual row/source offsets
touching each USED physical window are retained, so current
coarse field changes outside those complete reads do not
change the restricted mean or covariance. This does not
imply that different full masks or unrelated local windows
are identical, or that omitted true tests may be ignored. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
noncomputable section
variable {I G R:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]
variable (w w':Windows I G)(A A':Rows G R)(U:Finset I)

/-- Only the true used windows, with every touching original
row and its full offset, are compared. No condition on any
other original active output column. -/
theorem actualOldPriorUsedWindowSame432
    (hLoc:∀i:U,w.loc i.1=w'.loc i.1)
    (hPatch:∀i:U,w.patch i.1=w'.patch i.1)
    (hActive:∀i:U,∀x∈w.patch i.1,x∈w.active↔x∈w'.active)
    (hLinear:∀i:U,∀r x,x∈w.patch i.1→x∈w.active→A.L r x=A'.L r x)
    (hOffset:∀i:U,∀r x,x∈w.patch i.1→x∈w.active→A.L r x≠0→A.f r=A'.f r):
    ((actualUsedCoordinateWindow w U).cov A=(actualUsedCoordinateWindow w' U).cov A')∧
    ((actualUsedCoordinateWindow w U).mean A=(actualUsedCoordinateWindow w' U).mean A'):=by
  let W:=actualUsedCoordinateWindow w U
  let W':=actualUsedCoordinateWindow w' U
  change W.cov A=W'.cov A' ∧ W.mean A=W'.mean A'
  apply actualWindowCompletion W W' A A'
  · ext i
    exact hLoc i
  · funext i
    exact hPatch i
  · exact hActive
  · exact hLinear
  · exact hOffset

theorem actualOldPriorUsedPrecisionSame432
    (hCov:(actualUsedCoordinateWindow w U).cov A=(actualUsedCoordinateWindow w' U).cov A')
    (y:ℝ):
    actualHeldLocalPrecision w A U y=actualHeldLocalPrecision w' A' U y:=by
  unfold actualHeldLocalPrecision
  rw [hCov]

/-- Coefficient must be the actual same transported chosen
source on the common used z (for the later marked case from
ActualOldLaterInheritedAssignmentReadEq432). Then the whole
normalized reverse conditional read is identical without
changing its covariance, normalization or actual chart. -/
theorem actualOldPriorUsedConditionalReadEq432
    (hCov:(actualUsedCoordinateWindow w U).cov A=(actualUsedCoordinateWindow w' U).cov A')
    (y:ℝ)(β:ℂ)(F F':(U→ℝ)→ℂ)(hF:∀z,F z=F' z):
    (∫z:U→ℝ,F z*actualComplexDensity (actualHeldLocalPrecision w A U y) β z)=
      ∫z:U→ℝ,F' z*actualComplexDensity (actualHeldLocalPrecision w' A' U y) β z:=by
  rw [actualOldPriorUsedPrecisionSame432 w w' A A' U hCov y]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [hF z]

end
end Step17Source.Occupied.Marked
