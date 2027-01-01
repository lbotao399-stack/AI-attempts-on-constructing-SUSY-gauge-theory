import PencilFrame

/-! The affine pencil loses at most one quarter of the additive shear
error. A squared endpoint margin of 97/120 pays this cost and recovers
the same 7/60 interior bound as in the commuting case. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

theorem K_pencil_gap (A B G L : Op I) (sa : IsSelfAdjoint A) (sb : IsSelfAdjoint B)
    (gsa : IsSelfAdjoint G) (gs : G*G=1)
    (a : (97/120:ℝ) • (1:Op I) ≤ A*A) (b : (97/120:ℝ) • (1:Op I) ≤ B*B)
    (ra : L-1 ≤ hermPart (G*A)) (rb : L-1 ≤ hermPart (G*B))
    (δ : (A-B)*(A-B) ≤ (2:ℝ) • L + (1/30:ℝ) • (1:Op I))
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (7/60:ℝ) • (1:Op I) ≤ pencilPoint A B t * pencilPoint A B t := by
  let H := pencilPoint A B t
  have e : (97/120:ℝ) • (1:Op I) ≤ pencilPoint (A*A) (B*B) t := by
    refine le_trans (le_of_eq ?_) (add_le_add
      (smul_le_smul_of_nonneg_left a (sub_nonneg.mpr hi))
      (smul_le_smul_of_nonneg_left b lo))
    module
  have d : 0 ≤ (A-B)*(A-B) := by
    simpa only [(sa.sub sb).star_eq] using star_mul_self_nonneg (A-B)
  have q := (smul_le_smul_of_nonneg_right
    (show t*(1-t) ≤ 1/4 by nlinarith [sq_nonneg (t-1/2)]) d).trans
    (smul_le_smul_of_nonneg_left δ (by norm_num : (0:ℝ) ≤ 1/4))
  have bound : (4/5:ℝ) • (1:Op I) - (1/2:ℝ) • L ≤ H*H := by
    rw [show H = pencilPoint A B t from rfl,pencil_square]
    exact le_trans (le_of_eq (by module)) (sub_le_sub e q)
  have r := (smul_le_smul_of_nonneg_left (pencil_kinetic A B G L ra rb t lo hi)
      (by norm_num : (0:ℝ) ≤ 1/2)).trans (pencil_young H G (pencil_self A B sa sb t) gsa gs)
  change _ ≤ H*H
  apply sub_nonneg.mp
  refine (smul_nonneg (by norm_num : (0:ℝ) ≤ 2/3)
    (sub_nonneg.mpr (add_le_add bound r))).trans_eq ?_
  module

theorem K_trace [Nonempty I] (W V : WilsonFrame I) (j : Axis)
    (ch : W.chir = V.chir) (lap : W.lap j = V.lap j)
    (a : (97/120:ℝ) • (1:Op I) ≤ W.H*W.H) (b : (97/120:ℝ) • (1:Op I) ≤ V.H*V.H)
    (δ : (W.H-V.H)*(W.H-V.H) ≤ (2:ℝ) • V.lap j + (1/30:ℝ) • (1:Op I)) :
    (W.chir * (1-W.overlap)).trace = (V.chir * (1-V.overlap)).trace := by
  have ra : V.lap j - 1 ≤ hermPart (V.chir*W.H) := by
    rw [← ch,← lap]
    exact pencil_real W j
  have t := smul_le_smul_of_nonneg_right (by norm_num : (4/5:ℝ) ≤ 97/120)
    (zero_le_one : (0:Op I) ≤ 1)
  have sa := pencil_safe W (t.trans a)
  have sb := pencil_safe V (t.trans b)
  let H : unitInterval → Op I := fun t => pencilPoint W.H V.H t.val
  have cont : Continuous H := by
    unfold H pencilPoint
    fun_prop
  have p : H 0 = W.H := by
    change pencilPoint W.H V.H 0 = W.H
    simp [pencilPoint]
  have q : H 1 = V.H := by
    change pencilPoint W.H V.H 1 = V.H
    simp [pencilPoint]
  have eq := pencil_family H cont (fun t => pencil_self W.H V.H sa.self sb.self t.val)
    (fun t => pencil_norm W.H V.H sa sb t.val t.property.1 t.property.2)
    (fun t => K_pencil_gap W.H V.H V.chir (V.lap j) sa.self sb.self V.chirSA V.chirSq a b
      ra (pencil_real V j) δ t.val t.property.1 t.property.2) 0 1 (p.symm ▸ sa) (q.symm ▸ sb)
  rw [p,q] at eq
  rw [pencil_overlap,pencil_overlap,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_sub,
    Matrix.trace_sub,ch,eq]

#print axioms K_pencil_gap
#print axioms K_trace
end Actual1655.EvenFlux
