import Step05ActualFirstHeldPhysicalPrMeasurable432

/-! Actual one held coordinate vector, chart and Haar multiplier
measurable. The globally defined smooth extensions are precisely
the original radial chart/outer functions evaluated on same a. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory
open scoped BigOperators
variable {N:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)

theorem actualFirstHeldBroadChartMeasurable432
    (chart:Link (N*2).val→(Fin 3→ℝ)→ℝ)
    (hchart:∀e,Measurable (chart e))(e:Link (N*2).val):
    Measurable (fun z:A.used→ℝ=>actualHeldBroadChartValue432 A.w A.rows
      (Real.sqrt A.y)⁻¹ chart (actualHeldCompletion A.used z A.unused) e):=
  (hchart e).comp (measurable_pi_lambda _ (fun c=>actualFirstHeldCoordinateMeasurable432 A (e,c)))

theorem actualFirstHeldHaarRatioMeasurable432(e:Link (N*2).val):
    Measurable (fun z:A.used→ℝ=>actualHeldRegularHaarRatio432 A.w A.rows
      (Real.sqrt A.y)⁻¹ (actualHeldCompletion A.used z A.unused) e):=by
  have hr:Measurable (fun z:A.used→ℝ=>Real.sqrt (∑ c:Fin 3,
    (actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
      (actualHeldCompletion A.used z A.unused) (e,c))^2)):=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _
      (fun c _=>(actualFirstHeldCoordinateMeasurable432 A (e,c)).pow 2))
  exact actualOldOwnerHaarSincRatioMeasurable432.comp hr

theorem actualFirstHeldHaarProtectedMeasurable432
    (outer:Link (N*2).val→(Fin 3→ℝ)→ℝ)(houter:∀e,Measurable (outer e))
    (e:Link (N*2).val):
    Measurable (fun z:A.used→ℝ=>
      actualHeldBroadChartValue432 A.w A.rows (Real.sqrt A.y)⁻¹ outer
        (actualHeldCompletion A.used z A.unused) e *
      actualHeldRegularHaarRatio432 A.w A.rows (Real.sqrt A.y)⁻¹
        (actualHeldCompletion A.used z A.unused) e) :=
    (actualFirstHeldBroadChartMeasurable432 A outer houter e).mul
      (actualFirstHeldHaarRatioMeasurable432 A e)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldHaarProtectedMeasurable432
