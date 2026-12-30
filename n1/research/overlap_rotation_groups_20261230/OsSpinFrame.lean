import OsSpinBase
import OsSplit
import GoT.Lib.Lorentz

/-!
# The spin subgroup fixes time and preserves lengths in the tangent plane
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


open GoT.Lorentz Matrix

theorem turns_axis (A : rotations) : lorentz A.val (time 1) = time 1 := by
  have m : mink (time 1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mink,time,Fin.sum_univ_four,EuclideanSpace.single_apply,pauli]
  apply mink_inj
  rw [mink_lorentz,m,mul_one]
  exact A.property.2

theorem turns_time (A : rotations) (s : ℝ) : lorentz A.val (time s) = time s := by
  have j : time s = s • time 1 := by rw [time_as_smul s,time_as_smul 1,one_smul]
  rw [j,map_smul,turns_axis]

theorem turn_coordinate (A : rotations) (x : E4) : lorentz A.val x 0 = x 0 := by
  have j := mdot_lorentz A.val (time 1) x
  rw [turns_axis] at j
  simpa [mdot,time,Fin.sum_univ_three,EuclideanSpace.single_apply] using j

theorem spatial_length (x : E4) : ‖x - time (x 0)‖ ^ 2 = spaceSq x := by
  simp [PiLp.norm_sq_eq_of_L2,time,spaceSq,Fin.sum_univ_four,Fin.sum_univ_three,
    EuclideanSpace.single_apply]

theorem turns_length (A : rotations) (x : E4) :
    ‖lorentz A.val x - time (lorentz A.val x 0)‖ = ‖x - time (x 0)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [spatial_length,spatial_length]
  have a := lorentz_sq A.val x
  rw [turn_coordinate] at a
  exact sub_right_inj.mp a

#print axioms OsReflection.turns_axis
#print axioms OsReflection.turns_time
#print axioms OsReflection.turn_coordinate
#print axioms OsReflection.spatial_length
#print axioms OsReflection.turns_length
end OsReflection
