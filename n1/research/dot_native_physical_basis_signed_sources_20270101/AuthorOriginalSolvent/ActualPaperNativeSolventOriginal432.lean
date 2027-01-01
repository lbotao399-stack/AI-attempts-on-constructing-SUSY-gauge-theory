import ActualPaperNativeSolventTop432
import YM.CF.Reef.Aqua
namespace Paper
open YM YM.CF YM.CF.Reef YM.CF.SU YM.RG YM.WilsonStartup
noncomputable section
set_option maxHeartbeats 600000
/-- Literal original-name Aqua solvent body against the exact light copy. -/
theorem actualPaperNativeSolventOriginalEq432(T:PathData group):
    solvent T=actualPaperNativeSolvent432 T:=rfl
/-- Whole original physical CP startup path is exactly the native Wilson
path, including masked channels, not only on all-good configurations. -/
theorem actualPaperNativeSolventOriginalTop432(c:Clip):solvent (Design.top group c)=Design.top group c:=by
  rw [actualPaperNativeSolventOriginalEq432,actualPaperNativeSolventTop432]
end
end Paper
#print axioms Paper.actualPaperNativeSolventOriginalEq432
#print axioms Paper.actualPaperNativeSolventOriginalTop432
