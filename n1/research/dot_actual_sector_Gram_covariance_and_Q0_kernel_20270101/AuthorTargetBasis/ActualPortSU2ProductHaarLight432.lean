import ActualPortSU2HaarLight432
import ActualPortDoubledNativeLinks432

/-! Original native product Haar transported to the literal defining
matrix gauge field, with neither a change of lattice period nor a
change of local group. -/
namespace Paper
open Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 200000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure actualPortTargetHaarLight432 := by
  rw [← actualPortSU2MatrixHaarLight432]
  exact Measure.isProbabilityMeasure_map actualPortSU2MatrixContinuousLight432.measurable.aemeasurable

theorem actualPortSU2MatrixMeasurePreservingLight432 :
    MeasurePreserving actualPortSU2MatrixEquiv432 YM.CF.SU.group.probHaar actualPortTargetHaarLight432 :=
  ⟨actualPortSU2MatrixContinuousLight432.measurable,actualPortSU2MatrixHaarLight432⟩

def actualPortTargetGaugeMeasureLight432 (N:ℕ+) : Measure (TargetNativeGaugeField N) :=
  Measure.pi (fun _ => actualPortTargetHaarLight432)

theorem actualPortSU2ProductHaarLight432 (N:ℕ+) :
    MeasurePreserving (actualPortNativeGaugeField432 (N:=N))
      (YM.Wilson.prior YM.CF.SU.group N) (actualPortTargetGaugeMeasureLight432 N) := by
  unfold YM.Wilson.prior actualPortTargetGaugeMeasureLight432 actualPortNativeGaugeField432
  exact measurePreserving_pi _ _ (fun _ => actualPortSU2MatrixMeasurePreservingLight432)

end
end Paper
#print axioms Paper.actualPortSU2ProductHaarLight432
