import ActualPaperNativeOriginalCarrierPrimitiveEval432
import YM.Push.SECTOR_MEASURE.Bounds
/-! Literal original sector tagged density envelope, directly
from the actual branch-registered physical patch. Same raw orbit
pair, no substituted Gaussian or independent density. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.SU YM.Lattice YM.Wilson YM.RG YM.Push.SectorMeasure MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {m C B:Side}
local notation "N₀"=>Scree.mid m B
local notation "N₁"=>Scree.mid C B
theorem actualPaperNativeOriginalCarrierDensityEnvelope432(R':GramM N₁)
    (T:StepData (More N₀) (More N₁))(h:T.patch.Branches T.kernel SU.group):
    RG.Envelope (fun z:Orbit N₀×Orbit N₁=>T.density R'.beta z.2.1 z.1.1):=by
  unfold StepData.density
  exact RG.Envelope.sum univ (fun i (z:Orbit N₀×Orbit N₁)=>taggedKernel T R'.beta i z.2.1 z.1.1)
    (fun i=>env_tagged R'.beta i h (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst))
end
end Paper
#print axioms Paper.actualPaperNativeOriginalCarrierDensityEnvelope432
