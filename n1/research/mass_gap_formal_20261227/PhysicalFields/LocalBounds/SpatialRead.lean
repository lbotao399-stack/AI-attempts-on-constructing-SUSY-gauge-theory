import LocalBounds.RotationRepresentation
import LocalBounds.Timelike
import LocalBounds.Intrinsic

/-!
The two orderings of an odd smear use one rotation action and one joint
spectral measure construction. Uniform separation concerns distinct
rotations of the two copies, not only simultaneous rotation.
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

def Compose.timeAxes (A : Rotations S SU2) : Timelike.Axes SU2 where
  R := A.R
  mul := A.action
  transitive := A.axes
  measurable := A.cont.measurable

def Compose.spatialSpectrum (S : Model H ν) : Timelike.SpatialSpectrum H where
  P := S.proj
  T := S.spatial
  strong := S.spatial_strong
  contract _ hs := S.contract hs
  nested _ _ hs ht := S.nested hs ht
  plateau := S.plateau

def Compose.shellLocal (A : Rotations S SU2) (ψ adj : H) (r : ℝ) : Prop :=
  ∀ g k x y, r < ‖y-x‖ →
    ⟪S.spatial x (A.V g ψ), S.spatial y (A.V k ψ)⟫_ℂ +
    ⟪S.spatial y (A.V k adj), S.spatial x (A.V g adj)⟫_ℂ = 0

variable {A : Rotations S SU2} {ψ adj : H} {r : ℝ}

omit [CompleteSpace H] in
theorem Compose.shellLocal_flip (h : shellLocal A ψ adj r) : shellLocal A adj ψ r := by
  intro g k x y hxy
  rw [add_comm]
  exact h k g y x (by rw [norm_sub_rev]; exact hxy)

def Compose.localizedSmear (h : shellLocal A ψ adj r) : Timelike.Smear SU2 H where
  toSpatialSpectrum := spatialSpectrum S
  axes := timeAxes A
  V := A.V
  one := A.unit
  rot := A.strong
  ψ := ψ
  adj := adj
  radius := r
  locality := h
  spectral := S.μ ψ
  finite := S.finite ψ
  covariance _ hs g := A.mass g ψ hs

theorem Compose.localized_columns (action : ∀ x, m.U x = S.U (-x))
    (h : shellLocal A ψ adj r) :
    (localizedSmear h).spectral = physicalMeasure m ψ ∧
    (localizedSmear (shellLocal_flip h)).spectral = physicalMeasure m adj ∧
    ∀ K, MeasurableSet K → (localizedSmear h).P K = physicalProj m K ∧
      (localizedSmear (shellLocal_flip h)).P K = physicalProj m K := by
  rw [physical_measure action]
  refine ⟨rfl,rfl,fun K hK => ?_⟩
  rw [physical_projection action hK]
  exact ⟨rfl,rfl⟩

theorem Compose.spatial_motion (action : ∀ x, m.U x = S.U (-x)) (x : Spatial) (v : H) :
    S.spatial x v = m.U (-merge (0,x)) v := by
  rw [action,neg_neg,Model.U,split_four]
  rfl

#print axioms XuGap.Compose.shellLocal_flip
#print axioms XuGap.Compose.localized_columns
#print axioms XuGap.Compose.spatial_motion
end XuGap
