import LocalBounds.SpinTurns

/-!
# Rotations on the physical Hilbert space

The same spin representation supplies the rotation operators. The
geometric vector action is fixed by the Pauli identification.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {ν : Measure X} {S : Spectral.Model H ν}
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}

def Compose.spinRotations (action : ∀ x, m.U x = S.U (-x)) (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v)) :
    Spectral.Rotations S SU2 where
  R := rotate
  V g := T g.val
  action := rotate_action
  unit := unit
  mul g h := mul g.val h.val
  cont := rotate_continuous
  strong v := (strong v).comp continuous_subtype_val
  axes := rotate_axis
  cov g x v := by
    have h := motion g.val (-merge x) v
    rw [action,action,map_neg,neg_neg,neg_neg,Model.U,Model.U,split_four,rotate_test] at h
    exact h

theorem Compose.rotate_translation (action : ∀ x, m.U x = S.U (-x)) (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (g : SU2) (x : Four) (v : H) :
    S.T x (T g.val v) = T g.val (S.T (turn (rotate g).symm x) v) :=
  (spinRotations action T unit mul strong motion).cov g x v

#print axioms XuGap.Compose.rotate_translation
end XuGap
