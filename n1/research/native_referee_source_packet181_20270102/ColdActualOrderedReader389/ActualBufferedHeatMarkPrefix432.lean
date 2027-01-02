import ActualBufferedHeatTermPrefix432
import ActualBufferedSparkCrossL432
import ActualBufferedMarkSupport432
/-! Literal place insertTop and microscopic both, using exact original
Spark.crossL on true helix. No independent polynomial mark. -/
noncomputable section
namespace YM.CF.Buffered.Heat
open YM YM.CF YM.CF.Window YM.CF.Tulip YM.CF.Lat YM.CF.Cube YM.CF.Fock YM.CF.Spark YM.CF.RP YM.Lattice
def both {n : Side} (f : Mark n) : Evaluation n := fun x=> f (x,x)
end YM.CF.Buffered.Heat
namespace YM.CF.Buffered.Heat
open YM YM.CF YM.CF.Window YM.CF.Tulip YM.CF.Lat YM.CF.Cube YM.CF.Fock YM.CF.Spark YM.CF.RP YM.Lattice
variable {m B:Side}
local notation "N" => CSide m B
def insertTop (f : Evaluation N) : RP.Test m B := fun x => crossL (helix _).symm (f x.1)
end YM.CF.Buffered.Heat
end
#print axioms YM.CF.Buffered.Heat.both
#print axioms YM.CF.Buffered.Heat.insertTop
