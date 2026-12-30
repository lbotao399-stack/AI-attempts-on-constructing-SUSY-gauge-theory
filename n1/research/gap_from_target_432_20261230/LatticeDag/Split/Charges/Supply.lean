import CoreClaim
import LatticeDag.Charges

/-!
# A theory with other numbers

The part of the module of the same name in `lattice_gap_dag_20261229` that the join theorem uses.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap Function

namespace LatticeDag.Action


/-- `T` with other numbers. -/
def withNumbers (T : Theory) (a : ℝ) (r rb : ℂ) : Theory := { T with a := a, r := r, rb := rb }


end LatticeDag.Action
