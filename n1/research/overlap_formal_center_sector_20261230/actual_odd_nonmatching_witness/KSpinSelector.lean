import KSpin

/-! Two disjoint pairs of selectors add to the identity on positive
chirality. The last pair is positive semidefinite. -/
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

theorem full_spin (W : WilsonFrame I) :
    (9/5:ℝ) • fullSelector W - (54:ℝ) • scalarLap W ≤ fullPlanes W := by
  have pair (i j : Axis) := shear_plane_spin W i j
  apply le_trans _ (add_le_add (shear_spin W)
    (add_le_add (add_le_add (pair 0 2 (by decide)) (pair 0 3 (by decide)))
      (add_le_add (pair 1 2 (by decide)) (pair 1 3 (by decide)))))
  rw [fullSelector,scalarLap,← scalarLap_formula,Fin.sum_univ_four]
  exact le_of_eq (by module)

theorem full_other (W : WilsonFrame I) (h : W.chir = -(planeJ W 0 1 * planeJ W 2 3))
    (v : I → ℂ) (hv : W.chir *ᵥ v = v) :
    (planeSelector W 0 3 + planeSelector W 1 2) *ᵥ v = v := by
  have e : planeJ W 0 3 * planeJ W 1 2 = planeJ W 0 1 * planeJ W 2 3 := by
    simp only [planeJ,Matrix.smul_mul,Matrix.mul_smul]
    rw [mul_assoc (W.gamma 0),← mul_assoc (W.gamma 3),W.cliff 3 1 (by decide),
      neg_mul,mul_assoc (W.gamma 1),W.cliff 3 2 (by decide),mul_neg,mul_neg,mul_neg,neg_neg,
      ← mul_assoc (W.gamma 0)]
  have t := congrArg (fun x => planeJ W 0 3 *ᵥ x) hv
  rw [h,← e,Matrix.neg_mulVec,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
    ← mul_assoc,planeJ_sq W 0 3 (by decide),one_mul] at t
  have d : planeSelector W 0 3 + planeSelector W 1 2 =
      1 + (1/2:ℝ) • (planeJ W 0 3 + planeJ W 1 2) := by
    unfold planeSelector planeJ
    module
  rw [d,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.add_mulVec,
    ← t,neg_add_cancel,smul_zero,add_zero]

theorem full_sel_nonneg (W : WilsonFrame I) (i j : Axis) (ne : i ≠ j) :
    0 ≤ planeSelector W i j := by
  have g := smul_nonneg (show (0:ℝ) ≤ 1/4 by norm_num) (formGram_nonneg ((1:Op I) + planeJ W i j))
  rw [formGram,star_add,star_one,planeJ_star W i j ne,add_mul,mul_add,mul_add,
    one_mul,one_mul,mul_one,planeJ_sq W i j ne] at g
  change 0 ≤ (1/2:ℝ) • (1+planeJ W i j)
  exact g.trans_eq (by module)

theorem full_positive {N : Side} (α : Axis → ℝ) (v : LineSite N → ℂ)
    (hv : (firstLine N fullLabel α).chir *ᵥ v = v) :
    2 * (star v ⬝ᵥ v).re ≤ tested (fullSelector (firstLine N fullLabel α)) v := by
  let W := firstLine N fullLabel α
  have chir : W.chir = -(planeJ W 0 1 * planeJ W 2 3) := by
    rw [planeJ,planeJ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Complex.I_mul_I,neg_smul,one_smul,neg_neg]
    let S := spin N (Fin 1)
    change S grading = S (gammaOp 0) * S (gammaOp 1) * (S (gammaOp 2) * S (gammaOp 3))
    unfold S
    rw [spin_mul,spin_mul,spin_mul,grading_rule,mul_assoc (gammaOp 0 * gammaOp 1)]
  have p : tested (spinSelector W) v = (star v ⬝ᵥ v).re := by
    rw [tested,shear_graded W chir v hv]
  have q : tested (planeSelector W 0 3 + planeSelector W 1 2) v = (star v ⬝ᵥ v).re := by
    rw [tested,full_other W chir v hv]
  have z := tested_mono (add_nonneg (full_sel_nonneg W 0 2 (by decide))
    (full_sel_nonneg W 1 3 (by decide))) v
  rw [tested,Matrix.zero_mulVec,dotProduct_zero,Complex.zero_re] at z
  have h : fullSelector W = spinSelector W + (planeSelector W 0 3 + planeSelector W 1 2)
      + (planeSelector W 0 2 + planeSelector W 1 3) := by
    unfold fullSelector
    abel
  change _ ≤ tested (fullSelector W) v
  rw [h,tested_add,tested_add,p,q]
  linarith

#print axioms full_spin
#print axioms full_other
#print axioms full_sel_nonneg
#print axioms full_positive
end Actual1655.EvenFlux
