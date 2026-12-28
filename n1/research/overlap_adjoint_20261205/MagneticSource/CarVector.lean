import XuGap.MagneticFock947

/-!
# Polarized canonical anticommutators for the literal signed occupation functions
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.MagneticFock947
variable {N : ℕ}

theorem mixed_vector (u v : Fin N → ℂ) :
    annihilateVec u * createVec v + createVec v * annihilateVec u =
      (∑ i, star (u i)*v i) • (1 : Fock N →ₗ[ℂ] Fock N) := by
  unfold annihilateVec createVec
  simp only [mul_sum,sum_mul,smul_mul_assoc,mul_smul_comm,smul_sum,smul_smul]
  rw [sum_comm (f := fun i j => (v i * star (u j)) • (annihilateLinear j * createLinear i))]
  simp_rw [mul_comm (v _) (star (u _))]
  rw [←sum_add_distrib]
  simp_rw [←sum_add_distrib,←smul_add,mode_car_linear]
  simp [smul_ite,sum_smul]

theorem two_modes (i j : Fin N) :
    createLinear i * createLinear j + createLinear j * createLinear i = 0 := by
  apply LinearMap.ext
  intro v
  change create i (create j v) + create j (create i v) = 0
  by_cases e : i=j
  · rw [e,create_sq_zero,zero_add]
  rw [distinct_create_car _ _ e,neg_add_cancel]

theorem two_vector (u v : Fin N → ℂ) :
    createVec u * createVec v + createVec v * createVec u = 0 := by
  unfold createVec
  simp only [mul_sum,sum_mul,smul_mul_assoc,mul_smul_comm,smul_sum,smul_smul]
  rw [sum_comm (f := fun i j => (v i * u j) • (createLinear j * createLinear i))]
  simp_rw [mul_comm (v _) (u _)]
  rw [←sum_add_distrib]
  simp_rw [←sum_add_distrib,←smul_add,two_modes,smul_zero,sum_const_zero]

theorem vec_add (u v : Fin N → ℂ) : createVec (u+v) = createVec u + createVec v := by
  simp only [createVec,Pi.add_apply,add_smul,sum_add_distrib]

theorem vec_scale (c : ℂ) (u : Fin N → ℂ) : createVec (c • u) = c • createVec u := by
  simp only [createVec,Pi.smul_apply,smul_sum,smul_smul,smul_eq_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mixed_vector
#print axioms XuGap.MagneticGrid.two_modes
#print axioms XuGap.MagneticGrid.two_vector
#print axioms XuGap.MagneticGrid.vec_add
#print axioms XuGap.MagneticGrid.vec_scale
