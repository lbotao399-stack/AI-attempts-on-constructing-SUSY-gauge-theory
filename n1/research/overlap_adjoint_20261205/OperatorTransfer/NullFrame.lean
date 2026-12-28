import LinearKernel
import PhysicalAxes
import LocalBounds.RayAxis
import LocalBounds.TransferExtension

/-!
# The four real transfer coordinates in a unit spin frame

The two diagonal entries are null and the mixed entry is complex.
Its norm squared is the squared transverse distance to the axis.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

local notation "LinearChange" => Momentum →ₗ[ℝ] Momentum
local notation "Change" => Momentum ≃L[ℝ] Momentum

open SpatialInsertion
variable {I : Finset UniformGradient.Chart} {z : Z} {e t : ℝ}

def transverse (z : Z) (k : Momentum) := symbol (bar z) (perp z) k

theorem symbol_det (z y : Z) (k : Momentum) :
    ray z k * ray y k - symbol (bar z) y k * symbol (bar y) z k =
      conj (det z y) * det z y * (((k 0 : ℂ)+k 3)*((k 0 : ℂ)-k 3) -
        ((k 1 : ℂ)-Complex.I*k 2)*((k 1 : ℂ)+Complex.I*k 2)) := by
  simp only [ray,symbol,bar,det,map_sub,map_mul]
  ring

theorem transverse_conj (z : Z) (k : Momentum) :
    conj (transverse z k) = symbol (bar (perp z)) z k := by
  simp [transverse,symbol,bar]
  ring

theorem null_trace (hz : det z (perp z) = 1) (k : Momentum) :
    rayCoordinate z k + rayCoordinate (perp z) k = 2 * k 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,ray_coordinate,ray_coordinate,Complex.ofReal_ofNat]
  calc
    _ = det z (perp z) * (2 * (k 0 : ℂ)) := by simp [ray,symbol,bar,det,perp]; ring
    _ = _ := by rw [hz,one_mul]

theorem null_det (hz : det z (perp z) = 1) (k : Momentum) :
    rayCoordinate z k * rayCoordinate (perp z) k - Complex.normSq (transverse z k) =
      k 0 ^ 2 - k 1 ^ 2 - k 2 ^ 2 - k 3 ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,Complex.ofReal_mul,ray_coordinate,ray_coordinate,
    ← Complex.mul_conj,transverse_conj,transverse,symbol_det,hz,map_one,one_mul,one_mul]
  push_cast
  linear_combination (↑(k 2) : ℂ)^2 * Complex.I_sq

theorem four_pair (hz : direction z 0 = 1) (s : ℝ) (p : Spatial) :
    rayCoordinate z (four s p) = s + ⟪rayAxis z,p⟫_ℝ := by
  have hx : coordinates.symm (direction z) = four 1 (rayAxis z) := by
    ext i
    cases i using Fin.cases
    · exact hz
    · rfl
  change ⟪coordinates.symm (direction z),four s p⟫_ℝ = _
  rw [hx,four_inner,mul_one]

theorem transverse_sq (hz : direction z 0 = 1) (hd : det z (perp z) = 1)
    (s : ℝ) (p : Spatial) :
    Complex.normSq (transverse z (four s p)) = ‖p‖^2 - ⟪rayAxis z,p⟫_ℝ^2 := by
  have h := null_det hd (four s p)
  have a := null_trace hd (four s p)
  rw [four_pair hz] at a h
  rw [eq_sub_of_add_eq' a] at h
  have hp : ‖p‖^2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_three]
    change p 0 * p 0 + p 1 * p 1 + p 2 * p 2 = _
    ring
  rw [hp]
  change (s+⟪rayAxis z,p⟫_ℝ) * (2*s - (s+⟪rayAxis z,p⟫_ℝ)) -
    Complex.normSq (transverse z (four s p)) = s^2 - p 0^2 - p 1^2 - p 2^2 at h
  linear_combination -h

#print axioms XuGap.EnergyUnits.symbol_det
#print axioms XuGap.EnergyUnits.transverse_conj
#print axioms XuGap.EnergyUnits.null_trace
#print axioms XuGap.EnergyUnits.null_det
#print axioms XuGap.EnergyUnits.four_pair
#print axioms XuGap.EnergyUnits.transverse_sq
end EnergyUnits
end XuGap
