import LocalBounds.SpinBoost
import LocalBounds.SiteFrame

/-!
The boost direction is fixed by the same normalized spinor as the
transfer probe. The Pauli convention is the one in the given
translation action. A perpendicular spatial offset stays fixed.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose UniformGradient
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

variable {L : Finset UniformGradient.Chart} {z : UniformGradient.Z} {e : ℝ}


def Compose.rayAxis (z : UniformGradient.Z) := (Spectral.split (direction z)).2

theorem Compose.ray_axis_unit (hz : direction z 0 = 1) : ‖rayAxis z‖ = 1 := by
  have h : ‖rayAxis z‖^2 = 1 := by
    rw [rayAxis,split_spatial_sq,← null_direction,hz,one_pow]
  nlinarith [norm_nonneg (rayAxis z)]

def Compose.spinorProduct (A : Mat2) (z : UniformGradient.Z) : UniformGradient.Z :=
  (A 0 0*z.1 + A 0 1*z.2,A 1 0*z.1 + A 1 1*z.2)

def Compose.pullSpinor (h : SL2) (z : UniformGradient.Z) : UniformGradient.Z :=
  spinorProduct ((h:Mat2)ᴴ) z

theorem Compose.pauli_spinor (z : UniformGradient.Z) :
    spinorProduct (spatialPauli (rayAxis z)) z = (direction z 0 : ℂ) • z := by
  have h₀ : merge (0,rayAxis z) 0 = 0 := rfl
  have h₁ : merge (0,rayAxis z) 1 = direction z 1 := rfl
  have h₂ : merge (0,rayAxis z) 2 = direction z 2 := rfl
  have h₃ : merge (0,rayAxis z) 3 = direction z 3 := rfl
  apply Prod.ext <;> apply Complex.ext <;>
    simp [spinorProduct,spatialPauli,pauli,h₀,h₁,h₂,h₃,direction,ray,
      UniformGradient.axis,symbol,bar,EuclideanSpace.single_apply] <;> ring

theorem Compose.probe_axis (p : Probe L) :
    ‖rayAxis p.spinor‖ = 1 := ray_axis_unit p.normalized.1

#print axioms XuGap.Compose.ray_axis_unit
#print axioms XuGap.Compose.pauli_spinor
#print axioms XuGap.Compose.probe_axis
end XuGap
