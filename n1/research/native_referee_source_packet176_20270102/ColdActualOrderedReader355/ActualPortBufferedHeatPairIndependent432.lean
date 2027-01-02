import ActualPortOriginalChargeIndependent432
import YM.CF.Phase.Bridges
import YM.CF.Phase.Law
/-! Actual original Buffered heat seed Phase.pair is independent of
the gauge field and of the same cue tag in the SU(2) adjoint port.
Exact original cue law has total mass one; the additional nontrivial
Pinning.cabin counterterm is NOT dropped or assumed independent. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Phase YM.CF.Brace YM.Lattice Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 600000
theorem actualPortBufferedHeatPairIndependent432(m B:Side)(U V:Skin m B)(x y:Cue m):
    Phase.pair m B U x=Phase.pair m B V y:=by
  unfold Phase.pair bow
  exact actualPortNativeCfieldIndependent432 _ _ _
theorem actualPortBufferedHeatPairConst432(m B:Side)(U:Skin m B)(x:Cue m)(v:Site (CSide m B)→Vect):
    Phase.pair m B U x=Cfield v:=by
  unfold Phase.pair bow
  exact actualPortNativeCfieldIndependent432 _ _ _
theorem actualPortBufferedHeatCueMass432(m B:Side)(U:Skin m B):
    (∫x:Cue m,law m B U x ∂rains m)=1:=rain_law m B U
end
end Paper
#print axioms Paper.actualPortBufferedHeatPairIndependent432
#print axioms Paper.actualPortBufferedHeatPairConst432
#print axioms Paper.actualPortBufferedHeatCueMass432
