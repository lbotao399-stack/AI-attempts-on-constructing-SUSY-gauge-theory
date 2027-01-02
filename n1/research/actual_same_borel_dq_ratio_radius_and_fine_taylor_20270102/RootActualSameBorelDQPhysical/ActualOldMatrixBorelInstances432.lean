import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! The literal finite matrices in original physical DQ have
the entrywise product Borel structure, same ordinary matrix
topology. No change of ambient real/complex norm or group law. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
instance actualOldMatrixMeasurableSpace432 {m n R:Type*}[MeasurableSpace R]:
    MeasurableSpace (Matrix m n R):=
  inferInstanceAs (MeasurableSpace (m→n→R))

instance actualOldMatrixBorelSpace432 {m n R:Type*}[Countable m][Countable n]
    [TopologicalSpace R][SecondCountableTopology R][MeasurableSpace R][BorelSpace R]:
    BorelSpace (Matrix m n R):=
  inferInstanceAs (BorelSpace (m→n→R))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldMatrixBorelSpace432
