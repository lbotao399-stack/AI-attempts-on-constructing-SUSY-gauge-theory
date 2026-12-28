import MatchWeights
import LocalBounds.WeylLaw

/-!
# The original dotted law from the two undotted charges
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {T : SL2 → H ≃ₗᵢ[ℂ] H}

omit [MeasurableSpace L] in
theorem physical_bar (same : q.physical = Z.fields.susy) (z : UniformGradient.Z) :
    spinCharge q.physical z = Z.coreBar (components (bar z)) := by
  rw [same,ContinuumSector.coreBar,columns_bar]
  rfl

theorem bar_covariant (law : B.chargeLaw) (r : L) (u : WeylPair)
    (x : J.resolution.smooth) :
    Z.coreBar (B.matrix r u) (Z.action.transform r x) =
      Z.action.transform r (Z.coreBar u x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨a,rfl⟩ : ∃ a, Z.action.transform r a = y :=
    ⟨_,Z.action.transform_inv r y⟩
  rw [← Z.core_pair,SpinKinematics.spin_covariant law,Z.action.transform_inner,
    Z.action.transform_inner,Z.core_pair]

theorem dotted_law (same : q.physical = Z.fields.susy) (spin : spinMatch B T)
    (law : B.chargeLaw) : dottedLaw q T := by
  intro h z u v hv
  obtain ⟨r,mat,act⟩ := spin h
  have hx : Z.action.transform r u = v := Subtype.ext ((act u).symm.trans hv)
  have k := bar_covariant law r (components (bar (pullSpinor h z))) u
  rw [hx,mat,← pull_column,redo_columns,pull_column] at k
  rw [physical_bar q same,physical_bar q same,k,act]
  rfl

#print axioms XuGap.EnergyUnits.physical_bar
#print axioms XuGap.EnergyUnits.bar_covariant
#print axioms XuGap.EnergyUnits.dotted_law
end EnergyUnits
end XuGap
