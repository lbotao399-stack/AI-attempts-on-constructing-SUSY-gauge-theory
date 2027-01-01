import TargetOverlapRow.Footprint

/-! The differentiated finite polynomial vanishes under either geometric exclusion. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

def excluded (m : ℕ) (e : Paper.Lattice N × Fin 4) (x y : Component N) : Prop :=
  far m x.1 e ∨ 1 + m * 2 < separation x.1 y.1

def polySlope (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (m : ℕ) : FieldOp N :=
  fderiv ℝ (fun T => approxP T m) (hermitianWilson cut V) (hermitianSlope cut V e a)

theorem stops (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3)
    (m : ℕ) (x y : Component N) (d : excluded m e x y) :
    polySlope cut V e a m x y = 0 := by
  let entry := (Matrix.entryLinearMap ℝ ℂ x y).toContinuousLinearMap
  let A := fun t : ℝ => hermitianWilson cut (turnLink e a t V)
  have h := ((approximate_smooth m) (A 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (hermitian_deriv cut V e a)
  have v := entry.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have f : (fun t => entry (approxP (A t) m)) =
      (fun _ => approxP (hermitianWilson cut V) m x y) := by
    funext t
    change approxP (hermitianWilson cut (turnLink e a t V)) m x y = _
    rcases d with d|d
    · exact local_poly cut V e a t m x y d
    rw [← hermitian_is, ← hermitian_is cut V]
    exact ((approximateLocal (N := N) adjointHom cut m).stops _ _ _ d).trans
      ((approximateLocal (N := N) adjointHom cut m).stops _ _ _ d).symm
  have k : HasDerivAt (fun t => entry (approxP (A t) m)) (polySlope cut V e a m x y) 0 := by
    dsimp only [A] at v
    rw [turnLink_zero] at v
    exact v
  rw [f] at k
  exact k.unique (hasDerivAt_const _ _)

end
end TargetOverlapRow

#print axioms TargetOverlapRow.excluded
#print axioms TargetOverlapRow.polySlope
#print axioms TargetOverlapRow.stops
