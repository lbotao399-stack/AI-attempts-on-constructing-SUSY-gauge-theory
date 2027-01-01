import TargetReconstruction.Rotation.IntegrateAxes

/-! # Lifts of four coordinate planes to the two elementary circles -/

namespace TargetReconstruction.Rotation.Integration
open Matrix Paper Complex
open scoped ComplexConjugate ContDiff Topology
noncomputable section

lemma quat (x : Space) :
    quaternion x =
      !![(x 3 : ℂ) - x 2 * I, -(x 1 : ℂ) - x 0 * I;
         (x 1 : ℂ) - x 0 * I, (x 3 : ℂ) + x 2 * I] := by
  ext i j
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;>
    simp [quaternion, pauli, Fin.sum_univ_three]

lemma quatInj : Function.Injective quaternion := by
  intro p q h
  rw [quat, quat] at h
  have a := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) h
  have b := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 0) h
  simp [Complex.ext_iff] at a b
  ext i
  fin_cases i <;> simp_all

set_option maxHeartbeats 1500000
lemma liftZ (t : ℝ) : Turns (z t) (z t) (planar 2 3 (2*t)) := by
  intro x
  rw [quat, quat]
  ext i j
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;>
    simp [planar, mulVec, dotProduct, Fin.sum_univ_succ, z, Matrix.mul_apply,
      pow_two, Real.sin_two_mul, Real.cos_two_mul', -ofReal_sin, -ofReal_cos] <;>
    ring_nf <;>
    simp only [show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by
      linarith [Real.sin_sq_add_cos_sq t]] <;> ring

lemma liftZNeg (t : ℝ) : Turns (z (-t)) (z t) (planar 0 1 (2*t)) := by
  intro x
  rw [quat, quat]
  ext i j
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;>
    simp [planar, mulVec, dotProduct, Fin.sum_univ_succ, z, Matrix.mul_apply,
      pow_two, Real.sin_two_mul, Real.cos_two_mul', -ofReal_sin, -ofReal_cos] <;>
    ring_nf <;>
    simp only [show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by
      linarith [Real.sin_sq_add_cos_sq t]] <;> ring

lemma liftY (t : ℝ) : Turns (y t) (y t) (planar 0 2 (2*t)) := by
  intro x
  rw [quat, quat]
  ext i j
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;>
    simp [planar, mulVec, dotProduct, Fin.sum_univ_succ, y, Matrix.mul_apply,
      pow_two, Real.sin_two_mul, Real.cos_two_mul', -ofReal_sin, -ofReal_cos] <;>
    ring_nf <;>
    simp only [show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by
      linarith [Real.sin_sq_add_cos_sq t]] <;> ring

lemma liftYNeg (t : ℝ) : Turns (y t) (y (-t)) (planar 1 3 (2*t)) := by
  intro x
  rw [quat, quat]
  ext i j
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;>
    simp [planar, mulVec, dotProduct, Fin.sum_univ_succ, y, Matrix.mul_apply,
      pow_two, Real.sin_two_mul, Real.cos_two_mul', -ofReal_sin, -ofReal_cos] <;>
    ring_nf <;>
    simp only [show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by
      linarith [Real.sin_sq_add_cos_sq t]] <;> ring


end
end TargetReconstruction.Rotation.Integration
