import NullDilation

/-!
# Boosted spatial frequencies on the anisotropic shells

Only the three spatial components of the boosted transfer enter
the Fourier plateau. Represent these by a four-vector with the
same boosted spatial frequency and a controlled Euclidean norm.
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

theorem spatial_sq (p : Spatial) : ‖p‖^2 = p 0^2 + p 1^2 + p 2^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_three]
  change p 0*p 0 + p 1*p 1 + p 2*p 2 = _
  ring

theorem transverse_plane (hz : direction z 0 = 1) (hd : det z (perp z) = 1)
    (T : Spatial ≃ₗᵢ[ℝ] Spatial) (axis : T (EuclideanSpace.single 2 1) = rayAxis z)
    (s : ℝ) (p : Spatial) :
    (T.symm p 0)^2 + (T.symm p 1)^2 = Complex.normSq (transverse z (four s p)) := by
  have h : ⟪rayAxis z,p⟫_ℝ = T.symm p 2 := by
    rw [← axis,T.inner_map_eq_flip,EuclideanSpace.inner_single_left,map_one,one_mul]
  rw [transverse_sq hz hd,h,← T.symm.norm_map p,spatial_sq]
  ring

theorem longitudinal_sq (he : e ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (x y : ℝ) : 2*((t*x-e*y)/2)^2 ≤ x^2+y^2 := by
  have a : (t*x)^2 ≤ x^2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.1.le ht.2)
  have b : (e*y)^2 ≤ y^2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ he.1.le he.2)
  nlinarith only [a,b,sq_nonneg (t*x+e*y)]

theorem spatial_representative (hz : direction z 0 = 1) (hd : det z (perp z) = 1)
    (he : e ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (T : Spatial ≃ₗᵢ[ℝ] Spatial) (axis : T (EuclideanSpace.single 2 1) = rayAxis z)
    (s : ℝ) (p : Spatial) :
    ∃ v : Momentum, ‖v‖ ≤ e*t^4*‖zoom hd he.1 ht.1 (four s p)‖ ∧
      boostSpace e v = boostSpace e (four s (T.symm p)) := by
  let u := zoom hd he.1 ht.1 (four s p)
  obtain ⟨a,b,c,d⟩ := zoom_slots hd he.1 ht.1 (four s p)
  have h : ⟪rayAxis z,p⟫_ℝ = T.symm p 2 := by
    rw [← axis,T.inner_map_eq_flip,EuclideanSpace.inner_single_left,map_one,one_mul]
  have plus : s + T.symm p 2 = e*t^5*u 0 := by
    rw [four_pair hz,h] at a
    exact a
  have minus : s - T.symm p 2 = t^4*u 3 := by
    have tr : rayCoordinate z (four s p) + rayCoordinate (perp z) (four s p) = 2*s :=
      null_trace hd (four s p)
    rw [four_pair hz,h,d] at tr
    dsimp only [u]
    linarith
  let x := e*t^4*((t*u 0-e*u 3)/2)
  let v := coordinates.symm ![x,T.symm p 0,T.symm p 1,x]
  have h₀ := he.1
  refine ⟨v,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    change ‖v‖^2 ≤ (e*t^4*‖u‖)^2
    rw [four_sq,mul_pow,four_sq]
    change x^2 + (T.symm p 0)^2 + (T.symm p 1)^2 + x^2 ≤ _
    have aux := transverse_plane hz hd T axis s p
    rw [Complex.normSq_apply,b,c] at aux
    have l := mul_le_mul_of_nonneg_left (longitudinal_sq he ht (u 0) (u 3))
      (sq_nonneg (e*t^4))
    dsimp only [x,u] at *
    linear_combination l + aux
  · ext i
    fin_cases i
    · rfl
    · rfl
    · change ((x+x)/e-e*(x-x))/2 = ((s+T.symm p 2)/e-e*(s-T.symm p 2))/2
      rw [plus,minus]
      unfold x
      field_simp
      ring

#print axioms XuGap.EnergyUnits.spatial_sq
#print axioms XuGap.EnergyUnits.transverse_plane
#print axioms XuGap.EnergyUnits.longitudinal_sq
#print axioms XuGap.EnergyUnits.spatial_representative
end EnergyUnits
end XuGap
