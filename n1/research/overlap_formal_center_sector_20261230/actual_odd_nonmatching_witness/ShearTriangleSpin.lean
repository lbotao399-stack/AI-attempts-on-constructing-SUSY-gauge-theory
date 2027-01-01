import ShearTriangleForm

/-! Positive chirality on 111001. The additional signed plane generators
anticommute. Each direction appears in at most three kinetic terms. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem triangle_spin (W : WilsonFrame I) :
    (9/5:ℝ) • triangleSelector W - (54:ℝ) • scalarLap W ≤ trianglePlanes W := by
  have rel : W.lap 0 + W.lap 2 + (W.lap 3 + W.lap 0) ≤ (2:ℝ) • scalarLap W := by
    rw [scalarLap,← scalarLap_formula,Fin.sum_univ_four,← sub_nonneg]
    refine (add_nonneg (smul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (W.lap_nonneg 1))
      (add_nonneg (W.lap_nonneg 2) (W.lap_nonneg 3))).trans_eq ?_
    module
  apply le_trans _ (add_le_add (shear_spin W) (add_le_add
    (shear_plane_spin W 0 2 (by decide)) (shear_plane_spin W 3 0 (by decide))))
  rw [← sub_nonneg]
  refine (smul_nonneg (show (0:ℝ) ≤ 18 by norm_num) (sub_nonneg.mpr rel)).trans_eq ?_
  unfold triangleSelector
  module

theorem triangle_fixed (W : WilsonFrame I) :
    W.chir * triangleSelector W * W.chir = triangleSelector W := by
  rw [triangleSelector,mul_add,add_mul,spinSelector_chir,mul_add,add_mul,
    planeSelector_chir,planeSelector_chir]

theorem triangle_anti (W : WilsonFrame I) :
    planeJ W 0 2 * planeJ W 3 0 + planeJ W 3 0 * planeJ W 0 2 = 0 := by
  have h : W.gamma 0 * W.gamma 2 * (W.gamma 3 * W.gamma 0) +
      W.gamma 3 * W.gamma 0 * (W.gamma 0 * W.gamma 2) = 0 := by
    rw [← mul_assoc (W.gamma 3 * W.gamma 0),mul_assoc (W.gamma 3),W.gammaSq 0,mul_one,
      mul_assoc (W.gamma 0),W.cliff 3 0 (by decide),mul_neg,mul_neg,
      ← mul_assoc (W.gamma 2),W.cliff 2 0 (by decide),neg_mul,mul_neg,neg_neg,
      ← mul_assoc (W.gamma 0),← mul_assoc,W.gammaSq 0,one_mul,
      W.cliff 3 2 (by decide),add_neg_cancel]
  simp only [planeJ,Matrix.smul_mul,Matrix.mul_smul,← smul_add,h,smul_zero]

theorem triangle_low (W : WilsonFrame I) :
    (29/100:ℝ) • (1:Op I) ≤ planeSelector W 0 2 + planeSelector W 3 0 := by
  let S := planeJ W 0 2 + planeJ W 3 0
  have hs : star S = S := by
    unfold S
    rw [star_add,planeJ_star W 0 2 (by decide),planeJ_star W 3 0 (by decide)]
  have ss : S*S = (2:ℝ) • (1:Op I) := by
    unfold S
    rw [add_mul,mul_add,mul_add,planeJ_sq W 0 2 (by decide),planeJ_sq W 3 0 (by decide),
      ← add_assoc,add_assoc (1:Op I),triangle_anti]
    module
  have gram := star_mul_self_nonneg (S + (3/2:ℝ) • (1:Op I))
  rw [star_add,star_smul,star_one,hs,star_trivial] at gram
  simp only [add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,ss,one_mul,mul_one] at gram
  have slack := smul_nonneg (show (0:ℝ) ≤ 1/600 by norm_num) (zero_le_one : (0:Op I) ≤ 1)
  apply sub_nonneg.mp
  refine (add_nonneg (smul_nonneg (show (0:ℝ) ≤ 1/6 by norm_num) gram) slack).trans_eq ?_
  change _ = (1/2:ℝ) • (1+planeJ W 0 2) + (1/2:ℝ) • (1+planeJ W 3 0) - (29/100:ℝ) • (1:Op I)
  unfold S
  module

theorem triangle_positive {N : Side} (l : Label) (α : Axis → ℝ)
    (v : LineSite N → ℂ) (hv : (firstLine N l α).chir *ᵥ v = v) :
    129/100 * (star v ⬝ᵥ v).re ≤ tested (triangleSelector (firstLine N l α)) v := by
  have h := tested_mono (triangle_low (firstLine N l α)) v
  rw [tested_smul,tested_one] at h
  rw [triangleSelector,tested_add,show tested (spinSelector (firstLine N l α)) v =
    (star v ⬝ᵥ v).re by rw [tested,shear_positive l α v hv]]
  linarith

#print axioms triangle_spin
#print axioms triangle_fixed
#print axioms triangle_anti
#print axioms triangle_low
#print axioms triangle_positive
end Actual1655.EvenFlux
