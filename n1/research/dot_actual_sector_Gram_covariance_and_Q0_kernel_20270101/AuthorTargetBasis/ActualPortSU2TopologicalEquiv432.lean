import ActualPortSU2MatrixGroup432
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace Paper
open Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 150000
theorem actualPortSU2MatrixContinuousLight432 :
    Continuous actualPortSU2MatrixEquiv432 := by
  change Continuous (fun u:YM.CF.SU.E => (⟨YM.CF.SU.fund u, _⟩ : TargetMatrixSU2))
  exact YM.CF.SU.fund_cont.subtype_mk _

theorem actualPortSU2MatrixInverseContinuousLight432 :
    Continuous actualPortSU2MatrixEquiv432.symm := by
  change Continuous (fun u:TargetMatrixSU2 => (⟨⟨u.val,_⟩,_⟩ : YM.CF.SU.E))
  exact (continuous_subtype_val.subtype_mk _).subtype_mk _

end
end Paper
#print axioms Paper.actualPortSU2MatrixContinuousLight432
#print axioms Paper.actualPortSU2MatrixInverseContinuousLight432
