import XuGap.MultipletChart
import XuGap.OperatorLocality

/-! Compact chart tests intertwine the two physical charges, with the
descent convention removed by a single nonzero scalar. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
variable (C : MultipletChart Z F)

theorem read_pair_Q (p : Bool) (v : V) (f : SpaceTest) (i : Fin 2) :
    C.readTest (!p) f (F.Q i v) =
      Z.fields.susy.undotted i p (C.readTest p f v) ∧
    C.readTest (!p) f (F.bar i v) =
      Z.fields.susy.dotted i p (C.readTest p f v) := by
  simp only [MultipletChart.readTest, LinearMap.add_apply, LinearMap.smul_apply,
    F.hQ, F.hbar, Bool.not_not, map_add, map_smul, and_self]

theorem grade_add {R : Type*} [Ring R] [Algebra ℂ R] (A B X : R) (p : Bool) :
    gradedAction (A+B) p X = gradedAction A p X + gradedAction B p X := by
  cases p <;> simp only [gradedAction_even, gradedAction_odd, add_mul, mul_add] <;> abel

theorem spin_read (z : ℂ) (p : Bool) (f : SpaceTest) (v : V) :
    descentPhase • gradedAction (Z.fields.susy.spin z) p (C.readTest p f v) =
      C.readTest (!p) f ((F.Q 0 v + z • F.Q 1 v) + (F.bar 0 v + conj z • F.bar 1 v)) := by
  simp only [map_add, map_smul, (read_pair_Q C p v f _).1, (read_pair_Q C p v f _).2,
    Superalgebra.undotted, Superalgebra.dotted, Superalgebra.spin, Superalgebra.spinQ,
    Superalgebra.spinBar, grade_add, gradedAction_scalar, rotatedAction, LinearMap.smul_apply,
    smul_add]
  rw [smul_comm descentPhase z, smul_comm descentPhase (conj z)]

#print axioms XuGap.NativeSchwartz.read_pair_Q
#print axioms XuGap.NativeSchwartz.grade_add
#print axioms XuGap.NativeSchwartz.spin_read
end XuGap.NativeSchwartz
