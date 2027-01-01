import IndexFour.Statements
import WilsonCompare.Wilson

/-!
The comparison of two carriers is a theorem on main (`WilsonCompare.transfer`, Guo Shaoyang), so only `Tower` stays a named hypothesis.
-/

namespace IndexFour
open XuGap.ActualFiniteSU2OverlapU01

/-- The named hypothesis `Compare` holds. -/
theorem compare : Compare := fun _ _ _ _ _ _ _ _ _ _ M a b l r e => WilsonCompare.transfer M l r a b e

/-- **The actual index is divisible by four**, given the open statements of this directory and the refined links. -/
theorem four_dvd_index_of_tower (o : Open) (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (support : gaugeDensity r.beta U ≠ 0) (T : Tower (box r.geometry.n) U) : 4 ∣ XuGap.OriginalMeasure.indexValue r U :=
  four_dvd_index o compare r U support T

end IndexFour

#print axioms IndexFour.compare
