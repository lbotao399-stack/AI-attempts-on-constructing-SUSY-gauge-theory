import ActualPortSU2ProductHaarLight432
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The actual doubled matrix gauge-field transport is a measurable
equivalence, not just a measure preserving map. The Bochner pullback
therefore does not require an additional measurable-insertion premise. -/
namespace Paper
open YM YM.Lattice Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 400000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩

def actualPortSU2MatrixMeasurableEquiv432 : YM.CF.SU.E ≃ᵐ TargetMatrixSU2 where
  toEquiv := actualPortSU2MatrixEquiv432.toEquiv
  measurable_toFun := actualPortSU2MatrixContinuousLight432.measurable
  measurable_invFun := actualPortSU2MatrixInverseContinuousLight432.measurable

def actualPortGaugeMeasurableEquiv432 (N:ℕ+) :
    YM.Wilson.Config YM.CF.SU.group N ≃ᵐ TargetNativeGaugeField N :=
  MeasurableEquiv.piCongrRight (fun _=>actualPortSU2MatrixMeasurableEquiv432)

theorem actualPortGaugeMeasurableEquivApply432 (N:ℕ+)
    (U:YM.Wilson.Config YM.CF.SU.group N):
    actualPortGaugeMeasurableEquiv432 N U=actualPortNativeGaugeField432 U:=rfl

theorem actualPortGaugeIntegralTransport432 (N:ℕ+)(F:TargetNativeGaugeField N→ℂ):
    (∫U,F U ∂actualPortTargetGaugeMeasureLight432 N)=
      ∫U:YM.Wilson.Config YM.CF.SU.group N,F (actualPortNativeGaugeField432 U)
        ∂YM.Wilson.prior YM.CF.SU.group N:=by
  have he:Measure.map (actualPortGaugeMeasurableEquiv432 N)
      (YM.Wilson.prior YM.CF.SU.group N)=actualPortTargetGaugeMeasureLight432 N:=
    (actualPortSU2ProductHaarLight432 N).map_eq
  rw [←he,integral_map_equiv]
  rfl

end
end Paper
#print axioms Paper.actualPortGaugeMeasurableEquivApply432
#print axioms Paper.actualPortGaugeIntegralTransport432
