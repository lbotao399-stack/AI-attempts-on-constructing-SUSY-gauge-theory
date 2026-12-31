import ActualOwnerComplexHaarDeficit432
import ActualOwnerWindowDiagonalBand432
import ActualOldOwnerAncillaryCountDelay432

/-! Actual original scalar ancillary prices and exact logarithmic
comparison to the physical g band. This is the common scale input
for the actual complete generated owner numerics, no new law. -/
noncomputable section
namespace XuGap

def actualOldOwnerComplexChartG432 (j0 g:ℝ):ℝ:=
  actualOldOwnerChartG432 j0 g+(3/2:ℝ)*Real.log 3

def actualOldOwnerComplexChartG0_432 (j0:ℝ):ℝ:=
  max 0 (-Real.log ((Real.sqrt (2*Real.pi))^3*j0))+(3/2:ℝ)*Real.log 3+3

def actualOldOwnerPairedLogP432 (m M:ℝ):ℝ:=3*M/(2*m)

theorem actualOldOwnerComplexGLinear432 (j0 g x:ℝ)(hg:0<g)(hx:1≤x)
    (hlog:x=Real.log (1/g)):
    0≤actualOldOwnerComplexChartG432 j0 g ∧
    0≤actualOldOwnerComplexChartG0_432 j0 ∧
    actualOldOwnerComplexChartG432 j0 g≤actualOldOwnerComplexChartG0_432 j0*x:=by
  unfold actualOldOwnerComplexChartG432 actualOldOwnerComplexChartG0_432 actualOldOwnerChartG432
  rw [←hlog]
  have h0:0≤max 0 (-Real.log ((Real.sqrt (2*Real.pi))^3*j0)):=le_max_left _ _
  have h3:0≤(3/2:ℝ)*Real.log 3:=mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith [mul_nonneg (add_nonneg h0 h3) (sub_nonneg.mpr hx)]

end XuGap
