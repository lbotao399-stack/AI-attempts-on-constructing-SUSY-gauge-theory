import CarBasis

/-!
# Vector anticommutation, linearity and norm contraction on the actual spin-color space
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}

theorem field_car (u v : Fields n) (f : State n) :
    eraseField u (insertField v f) + insertField v (eraseField u f) = ⟪u,v⟫_ℂ • f := by
  apply asSite.injective
  rw [map_add,erase_eval,insert_eval,insert_eval,erase_eval,map_smul,←coefficient_inner]
  exact congrArg (fun L : Fock (fullCount n) →ₗ[ℂ] Fock (fullCount n) => L (asSite f))
    (mixed_vector (coefficients n u) (coefficients n v))

theorem insert_car (u v : Fields n) (f : State n) :
    insertField u (insertField v f) + insertField v (insertField u f) = 0 := by
  apply asSite.injective
  rw [map_add,insert_eval,insert_eval,insert_eval,insert_eval,map_zero]
  exact congrArg (fun L : Fock (fullCount n) →ₗ[ℂ] Fock (fullCount n) => L (asSite f))
    (two_vector (coefficients n u) (coefficients n v))

theorem erase_car (u v : Fields n) (f : State n) :
    eraseField u (eraseField v f) + eraseField v (eraseField u f) = 0 := by
  apply ext_inner_left ℂ
  intro g
  simp only [inner_add_right,←insert_adjoint,←inner_add_left,insert_car,inner_zero_left,inner_zero_right]

theorem insert_square (u : Fields n) (f : State n) : insertField u (insertField u f) = 0 := by
  have h := insert_car u u f
  rw [←two_smul ℂ,smul_eq_zero] at h
  exact h.resolve_left (by norm_num)

theorem insert_add (u v : Fields n) (f : State n) :
    insertField (u+v) f = insertField u f + insertField v f := by
  apply asSite.injective
  rw [map_add,insert_eval,insert_eval,insert_eval,map_add,vec_add,LinearMap.add_apply]

theorem insert_scale (c : ℂ) (v : Fields n) (f : State n) :
    insertField (c • v) f = c • insertField v f := by
  apply asSite.injective
  rw [map_smul,insert_eval,insert_eval,map_smul,vec_scale,LinearMap.smul_apply]

theorem insert_norm (v : Fields n) (f : State n) : ‖insertField v f‖ ≤ ‖v‖*‖f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←state_norm,insert_eval,←fock_coordinates_norm,←state_norm]
  exact createVec_energy_le _ _

theorem erase_norm (v : Fields n) (f : State n) : ‖eraseField v f‖ ≤ ‖v‖*‖f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←state_norm,erase_eval,←fock_coordinates_norm,←state_norm]
  exact annihilateVec_energy_le _ _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.field_car
#print axioms XuGap.MagneticGrid.insert_car
#print axioms XuGap.MagneticGrid.erase_car
#print axioms XuGap.MagneticGrid.insert_square
#print axioms XuGap.MagneticGrid.insert_add
#print axioms XuGap.MagneticGrid.insert_scale
#print axioms XuGap.MagneticGrid.insert_norm
#print axioms XuGap.MagneticGrid.erase_norm
