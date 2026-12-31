import ChargeLimit.EquationOverlap

/-! The spin matrices multiplying the actual Wilson and overlap
derivatives are unitary in the lattice operator norm. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

open YM.CF.Lat

lemma lift_unit (S : Op SpinIdx) (h : IsSelfAdjoint S) (u : S*S = 1) :
    onSpin (N:=N) S ∈ unitary (FieldOp N) := by
  rw [← spin_is]
  constructor <;> rw [spin_adj,h.star_eq,YM.CF.Lat.spin_mul,u,YM.CF.Lat.spin_one]

lemma gamma_unit (N : ℕ+) (i : Fin 4) :
    onSpin (N:=N) (gamma i) ∈ unitary (FieldOp N) :=
  lift_unit (gammaOp i) (gammaAdj i) (gammaOne i)

lemma chir_unit (N : ℕ+) :
    onSpin (N:=N) gammaFive ∈ unitary (FieldOp N) :=
  lift_unit grading gradingAdj gradingOne

end ChargeLimit.Tail
