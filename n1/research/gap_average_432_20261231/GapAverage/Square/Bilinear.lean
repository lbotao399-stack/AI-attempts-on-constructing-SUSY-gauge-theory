import GapAverage.Square.Nodes
import GapAverage.Square.Value
import LatticeDag.Recover

namespace GapAverage.Square

/-- In one vacuum the bilinear has a value whose square gives both the ring constant and the two-point coefficient. -/
theorem valueNode : ValueNode := by
  intro T t s half S ξ r
  have h : GoT.VS.Pre T :=
    { t, s, half with
      toFields := LatticeDag.NormFieldsWithDer.fields { t, s with }
      a_ne := Complex.ofReal_ne_zero.mpr t.a_pos.ne'
      vacuum_lor := VacuumBalance.vacuum_lor t.vacuum_trans t.vacuum_unique }
  obtain ⟨vev, val, -⟩ := GoT.VS.vacuumValue h
  exact ⟨vev T.φ, GoT.VS.value_squared h S ξ r _ (val T.φ), val T.φ, GoT.VS.chiral_pair h _ (val T.φ)⟩

end GapAverage.Square
