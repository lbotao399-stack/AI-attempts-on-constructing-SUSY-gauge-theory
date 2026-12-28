import SameMultiplet
import XuGap.ChargeFrame

/-!
# Low powers of the original four point operators

The energy and angular estimates come from the covariant single
multiplet. Only the ordinary real compact field actions are matched.
-/
noncomputable section
open MeasureTheory Filter Topology Asymptotics Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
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

include A in
theorem strict_line (law : B.chargeLaw) (cap : CapLift Z.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (unit : C.normalizedUnit one)
    (par : C.HasParity false φ) (val : C.point φ Z.fields.vacuum Z.fields.vacuum = v)
    (z : UniformGradient.Z) (w : Momentum) :
    LowLine C (φ-v • one) (F.rayCurrent (components (bar z))) (F.oneForm w (components z))
      (F.movingPrimitive w (components (bar z)) (components (perp z))
        (R (dottedQuartic (components (bar z))))) := by
  have d := A.low_line (SpinKinematics.all_frames law) cap scalar k unit par val w
    (components (bar z))
  rw [columns_bar,columns_perp] at d
  exact d

theorem four_powers (same : q.physical = Z.fields.susy) (t : splitTests C encode)
    (h : A.tensorFields) (law : B.chargeLaw) (cap : CapLift Z.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (unit : C.normalizedUnit one)
    (par : C.HasParity false φ) (val : C.point φ Z.fields.vacuum Z.fields.vacuum = v)
    (actual : compactFields (sameFields same F) (fieldRotations A h) encode v ℓ hz w) :
    (P.point (ℓ 0)).block =O[𝓝[>] (0:ℝ)] (fun E : ℝ => E^(2:ℝ)) ∧
    (P.point (ℓ 1)).block =O[𝓝[>] (0:ℝ)] (fun E : ℝ => E^((5:ℝ)/2)) ∧
    (P.point (ℓ 2)).block =O[𝓝[>] (0:ℝ)] (fun E : ℝ => E^((5:ℝ)/2)) ∧
    (P.point (ℓ 3)).block =O[𝓝[>] (0:ℝ)] (fun E : ℝ => E^(3:ℝ)) := by
  obtain ⟨m₀,m₁,m₂,m₃⟩ := four_matches A q same t h scalar unit actual
  have d := strict_line A law cap scalar k unit par val z w
  exact ⟨power_of_compact q same m₀ d.scalar,power_of_compact q same m₁ d.current,
    power_of_compact q same m₂ d.velocity,power_of_compact q same m₃ d.primitive⟩

#print axioms XuGap.EnergyUnits.strict_line
#print axioms XuGap.EnergyUnits.four_powers
end EnergyUnits
end XuGap
