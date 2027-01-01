import B7ActualOldChronologicalOneUsedLoopC2432
import ActualOldPriorClassicalRecordMeasurable432

/-! Actual old loop C2 one fixed chronological physical record
Borel on the same raw field, unscaled no beta. Original raw
and protected short alternatives, one true optional value. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Z:Type*}[MeasurableSpace Z]
variable (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
variable (r:ActualOldLoopC2Record432 N)

include hU in
theorem actualOldPriorLoopC2ValueMeasurable432:
    Measurable (fun z=>actualOldLoopC2Value432 r (U z)):=by
  unfold actualOldLoopC2Value432
  exact measurable_const.mul (Finset.measurable_sum _ (fun c _=>
    (actualOldStationaryBasedValueMeasurable432 U hU r.root (actualOldLoopC2Based432 r 0) c).mul
      (actualOldStationaryBasedValueMeasurable432 U hU r.root (actualOldLoopC2Based432 r 1) c)))

include hU in
theorem actualOldPriorLoopC2RawExponentMeasurable432
    (good:Z→Bool)(hg:MeasurableSet {z|good z=true})(hard:Z→ℝ)(hh:Measurable hard):
    Measurable (fun z=>if good z then -(hard z:ℂ)*actualOldLoopC2Value432 r (U z) else 0):=
  ((Complex.continuous_ofReal.measurable.comp hh).neg.mul
    (actualOldPriorLoopC2ValueMeasurable432 U hU r)).piecewise hg measurable_const

include hU in
theorem actualOldPriorLoopC2ShortExponentMeasurable432
    (outer:Z→ℝ)(ho:Measurable outer):
    Measurable (fun z=>if outer z=0 then 0 else -(outer z:ℂ)*actualOldLoopC2Value432 r (U z)):=
  Measurable.ite (measurableSet_eq ho measurable_const) measurable_const
    ((Complex.continuous_ofReal.measurable.comp ho).neg.mul
      (actualOldPriorLoopC2ValueMeasurable432 U hU r))

end
end Step17Source.Occupied.Marked
