import KSpinSelector
import ShearTriangleSpin

/-! Average with the chiral conjugate before bounding the spin penalties.
This removes the first-order terms involving a single gamma matrix. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem k_spin_tangent (M N X : Op I) :
    star (M+N) * X + star X * (M+N) - (2:ℝ) • formGram X ≤ formGram M + formGram N := by
  apply sub_nonneg.mp
  refine (add_nonneg (formGram_nonneg (M-X)) (formGram_nonneg (N-X))).trans_eq ?_
  simp only [formGram,star_sub,star_add,sub_mul,mul_sub,add_mul,mul_add]
  module

theorem k_spin_gram (M N A B J : Op I) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hj : star J = J) (hs : J*J = 1) (ca : Commute J A) (cb : Commute J B)
    (sum : M+N = (2:ℝ) • (1+J-A-J*B)) :
    (4:ℝ) • (1+J) - (8:ℝ) • (A+B) ≤ formGram M + formGram N := by
  apply le_trans _ (k_spin_tangent M N (1+J))
  apply sub_nonneg.mp
  have c := star_left_conjugate_nonneg (add_nonneg ha hb) (1-J)
  refine (smul_nonneg (show (0:ℝ) ≤ 2 by norm_num) c).trans_eq ?_
  rw [sum]
  simp only [formGram,star_sub,star_add,star_mul,star_smul,star_one,hj,
    (IsSelfAdjoint.of_nonneg ha).star_eq,(IsSelfAdjoint.of_nonneg hb).star_eq,star_trivial,
    sub_mul,mul_sub,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,mul_assoc,ca.eq,cb.eq,hs]
  rw [← mul_assoc J B J,cb.eq,mul_assoc B J J,hs,mul_one]
  module

theorem k_spin_sum (W : WilsonFrame I) (i j : Axis) :
    let J := planeJ W i j
    let M := topV W i + J * topV W j
    M + W.chir * M * W.chir = (2:ℝ) • (1+J-W.lap i-J*W.lap j) := by
  have c : W.chir * planeJ W i j = planeJ W i j * W.chir := by
    rw [planeJ,Matrix.mul_smul,Matrix.smul_mul,← mul_assoc,W.graded,neg_mul,
        mul_assoc,W.graded,mul_neg,neg_neg,mul_assoc]
  have turn (k : Axis) : W.chir * topV W k * W.chir = topU W k := by
    rw [topV_inc,mul_sub,mul_one,sub_mul,W.chirSq,← W.star_inc_mul_chir,
      mul_assoc,W.chirSq,mul_one,topU_inc]
  dsimp only
  rw [mul_add,add_mul,turn,← mul_assoc W.chir (planeJ W i j),c,
    mul_assoc (planeJ W i j),mul_assoc (planeJ W i j),turn]
  simp only [topV,topU,mul_sub,mul_add,mul_one]
  module

theorem k_spin_norm (W : WilsonFrame I) (i j : Axis) (ne : i ≠ j) :
    formGram (topV W i + planeJ W i j * topV W j) = (2:ℝ) • spinPenalty W i j := by
  have u := topU_unitary W i
  rw [← topU_star,← formGram_iso _ _ u.1,mul_add,u.2,← mul_assoc]
  exact (formGram_unit _ (formPair_unit _ _ _ u.1 (planeJ_star W i j ne)
    (planeJ_sq W i j ne) (topV_unitary W j).1)).1

theorem k_spin_plane (W : WilsonFrame I) (i j : Axis) (ne : i ≠ j) :
    (4:ℝ) • planeSelector W i j - (4:ℝ) • (W.lap i + W.lap j) ≤
      spinPenalty W i j + W.chir * spinPenalty W i j * W.chir := by
  let J := planeJ W i j
  let M := topV W i + J * topV W j
  have comm (k : Axis) : Commute J (W.lap k) :=
    ((W.spin_lap i k).mul_left (W.spin_lap j k)).smul_left _
  have g : formGram M = (2:ℝ) • spinPenalty W i j := k_spin_norm W i j ne
  have h : formGram (W.chir * M * W.chir) = (2:ℝ) • (W.chir * spinPenalty W i j * W.chir) := by
    rw [mul_assoc,formGram_iso _ _ (by rw [W.chirSA.star_eq,W.chirSq]),formGram,star_mul,
      W.chirSA.star_eq,← mul_assoc,mul_assoc W.chir,← formGram,g,Matrix.mul_smul,Matrix.smul_mul]
  have t := k_spin_gram M (W.chir*M*W.chir) _ _ J (W.lap_nonneg i) (W.lap_nonneg j)
    (planeJ_star W i j ne) (planeJ_sq W i j ne) (comm i) (comm j) (k_spin_sum W i j)
  rw [g,h] at t
  apply sub_nonneg.mp
  refine (smul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (sub_nonneg.mpr t)).trans_eq ?_
  change _ = _ - ((4:ℝ) • (1/2:ℝ) • (1+J) - _)
  module

theorem full_average (W : WilsonFrame I) :
    (4:ℝ) • fullSelector W - (12:ℝ) • scalarLap W ≤
      fullPlanes W + W.chir * fullPlanes W * W.chir := by
  have pair (i j : Axis) := k_spin_plane W i j
  have b := add_le_add (add_le_add (pair 0 1 (by decide)) (pair 2 3 (by decide)))
    (add_le_add (add_le_add (pair 0 2 (by decide)) (pair 0 3 (by decide)))
      (add_le_add (pair 1 2 (by decide)) (pair 1 3 (by decide))))
  apply sub_nonneg.mp
  refine (sub_nonneg.mpr b).trans_eq ?_
  rw [fullSelector,spinSelector,scalarLap,← scalarLap_formula,Fin.sum_univ_four]
  simp only [fullPlanes,bothPlanes,mul_add,add_mul]
  module

theorem triangle_average (W : WilsonFrame I) :
    (4:ℝ) • triangleSelector W - (12:ℝ) • scalarLap W ≤
      trianglePlanes W + W.chir * trianglePlanes W * W.chir := by
  have pair (i j : Axis) := k_spin_plane W i j
  have b := add_le_add (add_le_add (pair 0 1 (by decide)) (pair 2 3 (by decide)))
    (add_le_add (pair 0 2 (by decide)) (pair 3 0 (by decide)))
  have unused := add_nonneg (smul_nonneg (show (0:ℝ) ≤ 8 by norm_num) (W.lap_nonneg 1))
    (smul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (add_nonneg (W.lap_nonneg 2) (W.lap_nonneg 3)))
  apply sub_nonneg.mp
  refine (add_nonneg (sub_nonneg.mpr b) unused).trans_eq ?_
  rw [triangleSelector,spinSelector,scalarLap,← scalarLap_formula,Fin.sum_univ_four]
  simp only [trianglePlanes,bothPlanes,mul_add,add_mul]
  module

#print axioms k_spin_tangent
#print axioms k_spin_gram
#print axioms k_spin_sum
#print axioms k_spin_norm
#print axioms k_spin_plane
#print axioms full_average
#print axioms triangle_average
end Actual1655.EvenFlux
