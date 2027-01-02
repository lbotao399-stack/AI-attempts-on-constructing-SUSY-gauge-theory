import ActualBufferedPinningCabin432
import ActualPortBufferedHeatPairIndependent432
import YM.CF.Reflect.Center
import YM.Wilson.Law
/-! Exact original named Reflect.Merged / Sides scalar declarations,
without the full reflection proof modules. No different law.
The literal hard Nova.primal still needs its separate source. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.RP
open Function Fock Filter NormedSpace SU Lat Lattice Branch Cube Tenant Phase Mir Mir.Trip MeasureTheory Sample Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators Topology
attribute [local instance] opCStarAlgebra
abbrev ux := SU.group.probHaar
def barrow (m B : Side) : Measure (Skin m B) := fares _ ux
instance (m B): IsProbabilityMeasure (barrow m B) := by unfold barrow; infer_instance
def wheel (m B : Side) : Measure (Pack m B) := (barrow m B).prod (rains m)
instance (m B) : IsProbabilityMeasure (wheel m B) := by unfold wheel; infer_instance
def massR (m B : Side) (x : Pack m B) := Phase.law m B x.1 x.2
def top (m B : Side) (β : ℝ) (x : Pack m B) := Wilson.bare (G:=SU.group) β x.1
def net (m B : Side) (β : ℝ) (x:Pack m B) := massR m B x*top m B β x
def TallyR (m B : Side) (e β : ℝ) := {t:Pack m B|Guard t.1 e ∧ net m B β t≠0}
abbrev Glass (m B : Side) := FC (Xmind m B)
abbrev Test (m B : Side) := Pack m B→Glass m B
end YM.CF.RP
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Phase YM.CF.RP YM.CF.SU YM.Lattice YM.Wilson MeasureTheory
theorem actualBufferedHeatNetZero432(m B:Side)(x:Pack m B):
    net m B 0 x=Phase.law m B x.1 x.2:=by
  simp [net,massR,top,Wilson.bare]
theorem actualBufferedHeatTallyZero432(m B:Side)(e:ℝ)(x:Pack m B):
    x∈TallyR m B e 0↔Guard x.1 e∧Phase.law m B x.1 x.2≠0:=by
  unfold TallyR
  simp [actualBufferedHeatNetZero432]
end Paper
#print axioms Paper.actualBufferedHeatNetZero432
#print axioms Paper.actualBufferedHeatTallyZero432
