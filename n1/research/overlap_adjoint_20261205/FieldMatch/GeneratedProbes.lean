import GradedLabels
import ProbeMatch

/-!
# Canonical choice of all four fields, including the constant subtraction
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
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {φ one : V} {v : ℂ} {encode : Hook.S → τ} {z : UniformGradient.Z}
    {hz : det z (perp z) = 1} {ℓ : Fin 4 → Λ} {w : Momentum}
variable {A q} (D : GradedLabels A P q encode)

omit [MeasurableSpace L] in
theorem real_unit (t : splitTests C encode) (unit : C.normalizedUnit one)
    (f : hookTests.compact) :
    F.smear (encode f) false one = (∫ x, (hookTests.val f x : ℂ)) • 1 := by
  have hf : HasCompactSupport (Hook.S.val f) := f.property
  rw [← real_read t hf,unit _ (lifted_support hf)]
  have r : (∫ x, compactLift f hf x) = (∫ x, (hookTests.val f x : ℂ)) :=
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).integral_comp'
      (fun x => (hookTests.val f x : ℂ))
  rw [r]

def GradedLabels.probes (φ one : V) (v : ℂ) (z : UniformGradient.Z)
    (w : Momentum) : Fin 4 → Λ :=
  ![D.label false (φ - v • one),
    D.label true (F.rayCurrent (components (bar z))),
    D.label true (F.oneForm w (components z)),
    D.label false (F.movingPrimitive w (components (bar z)) (components (perp z))
      (R (dottedQuartic (components (bar z)))))]

theorem GradedLabels.probe_parity (φ one : V) (v : ℂ) (z : UniformGradient.Z)
    (w : Momentum) :
    let l := D.probes φ one v z w
    P.parity (l 0) = false ∧ P.parity (l 1) = true ∧ P.parity (l 2) = true ∧
    P.parity (l 3) = false :=
  ⟨D.parity _ _,D.parity _ _,D.parity _ _,D.parity _ _⟩

theorem GradedLabels.probe_fields (same : q.physical = Z.fields.susy)
    (t : splitTests C encode) (h : A.tensorFields)
    (scalar : PointScalar F φ) (unit : C.normalizedUnit one) (v : ℂ)
    (hz : det z (perp z) = 1) (w : Momentum) :
    compactFields (F := resolved P) (q := q) (sameFields same F)
      (fieldRotations A h) encode v (D.probes φ one v z w) hz w := by
  intro f
  obtain ⟨u₀,u₁,u₂,u₃⟩ := same_readings same scalar (fieldRotations A h) hz w (encode f)
  simp only [GradedLabels.probes,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,Matrix.cons_val_succ,resolved_read P q,D.smear,
    scalarTest,offsetTest,u₀,u₁,u₂,u₃,rotation_primitive,map_sub,map_smul,real_unit t unit,
    smul_smul]
  exact ⟨trivial,trivial,D.smear true (F.oneForm w (components z)) f,
    D.smear false (F.movingPrimitive w (components (bar z)) (components (perp z))
      (R (dottedQuartic (components (bar z))))) f⟩

#print axioms XuGap.EnergyUnits.real_unit
#print axioms XuGap.EnergyUnits.GradedLabels.probe_parity
#print axioms XuGap.EnergyUnits.GradedLabels.probe_fields
end EnergyUnits
end XuGap
