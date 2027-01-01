import LatticeDag.Split.Partition

namespace ChargeCalibration
open GoT
open scoped ComplexConjugate

/-- Coordinates in the actual spin frame. Time is index 0. -/
noncomputable def component (μ : Fin 4) : M2 →ₗ[ℂ] ℂ where
  toFun M := (∑ α, ∑ β, conj (tm μ α β) * M α β) / 2
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_div_assoc, Finset.mul_sum]
    refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem spin_table (μ ν : Fin 4) : component μ (tm ν) = if μ = ν then 1 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    norm_num [component, Fin.sum_univ_two, tm, pauli, Matrix.one_apply,
      Complex.conj_I, Complex.I_mul_I]

theorem spin_sum (μ : Fin 4) (z : Fin 4 → ℂ) :
    component μ (∑ ν, z ν • tm ν) = z μ := by
  simp [map_sum, spin_table, smul_eq_mul, mul_ite]

theorem spin_independent : LinearIndependent ℂ tm := by
  rw [Fintype.linearIndependent_iff]
  intro g h μ
  rw [← spin_sum μ g, h, map_zero]

theorem real_independent : LinearIndependent ℝ tm :=
  spin_independent.restrict_scalars (by
    intro x y h
    simpa [Complex.real_smul] using h)

end ChargeCalibration

#print axioms ChargeCalibration.spin_table
#print axioms ChargeCalibration.spin_sum
#print axioms ChargeCalibration.spin_independent
#print axioms ChargeCalibration.real_independent
