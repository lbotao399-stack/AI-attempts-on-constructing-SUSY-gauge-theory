import FormSpin
import FormConstants

/-! Spin rotations on the exact Wilson frame. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

variable (W : WilsonFrame I) (i j : Axis)

def planeJ := Complex.I • (W.gamma i * W.gamma j)
def topU := 1 - W.lap i + W.gamma i * W.diff i
def topV := 1 - W.lap i - W.gamma i * W.diff i

theorem planeJ_star (ne : i ≠ j) : star (planeJ W i j) = planeJ W i j := by
  rw [planeJ,star_smul,star_mul,(W.gammaSA i).star_eq,(W.gammaSA j).star_eq,
    Complex.star_def,Complex.conj_I,W.cliff j i ne.symm,neg_smul,smul_neg,neg_neg]

theorem planeJ_sq (ne : i ≠ j) : planeJ W i j * planeJ W i j = 1 := by
  rw [planeJ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    mul_assoc,← mul_assoc (W.gamma j),W.cliff j i ne.symm,neg_mul,mul_assoc,
    W.gammaSq,mul_one,mul_neg,W.gammaSq,neg_one_smul,neg_neg]

theorem topV_inc : topV W i = 1 - W.inc i := by
  rw [topV,WilsonFrame.inc,sub_add_eq_sub_sub]

theorem topU_inc : topU W i = 1 - star (W.inc i) := by
  rw [topU,W.star_inc]; abel

theorem topV_star : star (topV W i) = topU W i := by
  rw [topV_inc,star_sub,star_one,topU_inc]

theorem topU_star : star (topU W i) = topV W i := by rw [← topV_star,star_star]

theorem topV_unitary : topV W i ∈ unitary (Op I) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [topV_inc,star_sub,star_one,sub_mul,one_mul,mul_sub,
    mul_one,W.self_inc]
  abel

theorem topU_unitary : topU W i ∈ unitary (Op I) := by
  rw [← topV_star]
  exact Unitary.star_mem (topV_unitary W i)

theorem topU_herm : hermPart (topU W i) = 1 - W.lap i := by
  rw [hermPart,topU_star,topU,topV]
  module

theorem topV_herm : hermPart (topV W i) = 1 - W.lap i := by
  rw [hermPart,topV_star,topV,topU]
  module

theorem planeJ_comm : Commute (planeJ W i j) (hermPart (topU W i)) := by
  rw [topU_herm]
  exact (Commute.one_right _).sub_right
    (((W.spin_lap i i).mul_left (W.spin_lap j i)).smul_left _)

theorem plane_spin (ne : i ≠ j) :
    (1/2:ℝ) • (1+planeJ W i j) - (2:ℝ) • (W.lap i + W.lap j) ≤
      formPair (topU W i) (planeJ W i j) (topV W j) := by
  simpa only [topU_herm,topV_herm,sub_sub_cancel] using
    spin_pair_le _ _ _ (topU_unitary W i).1 (planeJ_star W i j ne)
      (planeJ_sq W i j ne) (topV_unitary W j).1 (planeJ_comm W i j)

theorem plane_range (ne : i ≠ j) :
    0 ≤ formPair (topU W i) (planeJ W i j) (topV W j) ∧
    formPair (topU W i) (planeJ W i j) (topV W j) ≤ (2:ℝ) • (1:Op I) :=
  formPair_range _ _ _ (topU_unitary W i).1 (planeJ_star W i j ne)
    (planeJ_sq W i j ne) (topV_unitary W j).1

#print axioms planeJ_star
#print axioms planeJ_sq
#print axioms topV_inc
#print axioms topU_inc
#print axioms topV_star
#print axioms topU_star
#print axioms topV_unitary
#print axioms topU_unitary
#print axioms topU_herm
#print axioms topV_herm
#print axioms planeJ_comm
#print axioms plane_spin
#print axioms plane_range
end Actual1655.EvenFlux
