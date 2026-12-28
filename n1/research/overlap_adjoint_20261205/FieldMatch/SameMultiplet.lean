import SmearPrimitive
import FieldRotations
import CompactSplit
import LocalBounds.CompactFields

/-!
# Four compact test identities with the very same charges

The equality of the superalgebras changes the indexing type only.
The centered scalar uses the normalized unit in the strict chart.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section
variable {D : Submodule ℂ H} {S S' : Superalgebra D} {φ : V}
    {M : PointMultiplet S V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {z : UniformGradient.Z}

def sameFields (same : S' = S) (M : PointMultiplet S V τ) :
    PointMultiplet S' V τ := same.symm ▸ M

theorem same_rotations (same : S' = S) (h : pointRotations M R) :
    pointRotations (sameFields same M) R := by
  cases same
  exact h

theorem same_readings (same : S' = S) (h : PointScalar M φ)
    (R : SU2 →* (V ≃ₗ[ℂ] V)) (hz : det z (perp z) = 1) (w : Momentum) (f : τ) :
    let N := sameFields same M
    (N.fz f).scalar = M.smear f false φ ∧
    nullField (N.fz f) z = M.smear f true (M.rayCurrent (components (bar z))) ∧
    offsetField (N.fz f) z (coordinates w) = M.smear f true (M.oneForm w (components z)) ∧
    offsetPrimitive (N.fz f) z (perp z) (N.smear f false (R (spinTurn z hz) N.Bstar))
        (coordinates w) =
      M.smear f false (M.movingPrimitive w (components (bar z)) (components (perp z))
        (R (spinTurn z hz) M.Bstar)) := by
  cases same
  exact ⟨(h.scalar f).symm,(ray_smear M f z).symm,(velocity_smear M f w z).symm,
    (primitive_smear M f w z _ _).symm⟩
end

variable [CompleteSpace H] {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {φ one : V} {v : ℂ} {encode : Hook.S → τ} {z : UniformGradient.Z}
    {hz : det z (perp z) = 1} {ℓ : Fin 4 → Λ} {w : Momentum}

theorem four_matches (same : q.physical = Z.fields.susy) (t : splitTests C encode)
    (h : A.tensorFields) (scalar : PointScalar F φ) (unit : C.normalizedUnit one)
    (actual : compactFields (sameFields same F) (fieldRotations A h) encode v ℓ hz w) :
    compactMatch q C false (φ-v • one) (ℓ 0) ∧
    compactMatch q C true (F.rayCurrent (components (bar z))) (ℓ 1) ∧
    compactMatch q C true (F.oneForm w (components z)) (ℓ 2) ∧
    compactMatch q C false (F.movingPrimitive w (components (bar z)) (components (perp z))
      (R (dottedQuartic (components (bar z))))) (ℓ 3) := by
  have d := same_readings same scalar (fieldRotations A h) hz w
  refine ⟨compact_centered q t unit v ?_,compact_of_real q t ?_,
    compact_of_real q t ?_,compact_of_real q t ?_⟩
  · intro f
    rw [(actual f).1,scalarTest,(d (encode f)).1]
  · exact fun f => (actual f).2.1.trans (d (encode f)).2.1
  · exact fun f => (actual f).2.2.1.trans (d (encode f)).2.2.1
  intro f
  rw [(actual f).2.2.2,(d (encode f)).2.2.2,rotation_primitive]

#print axioms XuGap.EnergyUnits.same_rotations
#print axioms XuGap.EnergyUnits.same_readings
#print axioms XuGap.EnergyUnits.four_matches
end EnergyUnits
end XuGap
