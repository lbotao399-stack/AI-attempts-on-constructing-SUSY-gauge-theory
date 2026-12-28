import LocalBounds.PointBoost

/-!
# The two transverse widths of the boosted transfer box

A spatial orthonormal basis ending in n has two columns fixed by the
boost. The Euclidean norm of the third column is at most 1/e.
-/
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap FourierTransform
namespace XuGap
open Compose Continuum Spectral
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 4700

variable {R : Spatial ≃ₗᵢ[ℝ] Spatial} {n : Spatial} {e C ρ : ℝ}

def Compose.framePlane (R : Spatial ≃ₗᵢ[ℝ] Spatial) : Spatial →L[ℝ] Spacetime :=
  merge.comp ((0 : Spatial →L[ℝ] ℝ).prod R.toContinuousLinearEquiv.toContinuousLinearMap)

theorem Compose.frame_plane_axes (R : Spatial ≃ₗᵢ[ℝ] Spatial) :
    spatialAxes (framePlane R) := by
  refine ⟨fun _ => rfl,fun x => ?_⟩
  change ‖Hook.spatial (merge (0,R x))‖ = ‖x‖
  rw [(split_merge _).2,R.norm_map]

theorem Compose.frame_boost_lift (R : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hn : ‖n‖ = 1) (he : 0 < e) (x : Spatial) :
    spatialLift (boostPlane n e (framePlane R)) x =
      covector (boost n e (0,R x)) := by
  change coordinates.symm (spinTest (spinBoost n e) (merge (0,R x))) = _
  rw [spin_boost_test hn he]
  rfl

theorem Compose.transverse_column (hR : R (EuclideanSpace.single 2 1) = n)
    (hn : ‖n‖ = 1) (he : 0 < e) (i : Fin 3) (hi : i ≠ 2) :
    ‖spatialLift (boostPlane n e (framePlane R)) (EuclideanSpace.single i 1)‖ = 1 := by
  let z : Spatial := EuclideanSpace.single i 1
  have h : ⟪n,R z⟫_ℝ = 0 := by
    rw [← hR,R.inner_map_map]
    simp [z,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,hi,Ne.symm hi]
  have hz : boost n e (0,R z) = (0,R z) := by simp [boost,h]
  rw [frame_boost_lift R hn he]
  change ‖covector (boost n e (0,R z))‖ = 1
  rw [hz]
  have hsq : ‖covector (0,R z)‖ ^ 2 = 1 := by
    simpa [z,EuclideanSpace.norm_single] using covector_norm (0,R z)
  nlinarith [norm_nonneg (covector (0,R z))]

theorem Compose.longitudinal_column (hR : R (EuclideanSpace.single 2 1) = n)
    (hn : ‖n‖ = 1) (he : e ∈ Ioc (0:ℝ) 1) :
    ‖spatialLift (boostPlane n e (framePlane R)) (EuclideanSpace.single 2 1)‖ ≤ 1/e := by
  rw [frame_boost_lift R hn he.1,hR]
  have h : boost n e (0,n) = ((1/e-e)/2,((1/e+e)/2) • n) := by
    simp only [boost,real_inner_self_eq_norm_sq,hn,one_pow,zero_sub,zero_add,mul_neg,mul_one,
      sub_neg_eq_add]
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      rw [sub_smul,one_smul]
      abel
  rw [h]
  have hp := he.1
  have hb : e ≤ 1/e := (le_div_iff₀ hp).mpr (by nlinarith [he.2])
  have hs : e^2 ≤ (1/e)^2 := pow_le_pow_left₀ hp.le hb 2
  have hv := covector_norm ((1/e-e)/2,((1/e+e)/2) • n)
  simp only [norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs] at hv
  nlinarith [one_div_pos.mpr hp]

theorem Compose.dual_column_bound (L : Spatial →L[ℝ] Spacetime) (k : Momentum) (i : Fin 3) :
    |(spatialLift L).adjoint k i| ≤ ‖spatialLift L (EuclideanSpace.single i 1)‖ * ‖k‖ := by
  have h := abs_real_inner_le_norm (spatialLift L (EuclideanSpace.single i 1)) k
  rw [← ContinuousLinearMap.adjoint_inner_right] at h
  simpa only [EuclideanSpace.inner_single_left,map_one,one_mul,mul_one] using h

#print axioms XuGap.Compose.frame_plane_axes
#print axioms XuGap.Compose.frame_boost_lift
#print axioms XuGap.Compose.transverse_column
#print axioms XuGap.Compose.longitudinal_column
#print axioms XuGap.Compose.dual_column_bound
end XuGap
