import MatchingGap

/-! A quantitative gap for an affine Hermitian pencil. The endpoint
assumptions relate the squared change to the same scalar kinetic term at
both endpoints. No commutation between those matrices is needed. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def pencilPoint (A B : Op I) (t : ℝ) := (1-t) • A + t • B

omit [Fintype I] [DecidableEq I] in
theorem pencil_self (A B : Op I) (sa : IsSelfAdjoint A) (sb : IsSelfAdjoint B)
    (t : ℝ) : IsSelfAdjoint (pencilPoint A B t) := by
  simp only [isSelfAdjoint_iff,pencilPoint,star_add,star_smul,star_trivial,sa.star_eq,sb.star_eq]

theorem pencil_norm (A B : Op I) (sa : Safe A) (sb : Safe B)
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : ‖pencilPoint A B t‖ ≤ 16 := by
  unfold pencilPoint
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg lo,Real.norm_of_nonneg (sub_nonneg.mpr hi)]
  linarith only [mul_le_mul_of_nonneg_left sa.bound (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left sb.bound lo]

omit [DecidableEq I] in
theorem pencil_square (A B : Op I) (t : ℝ) :
    pencilPoint A B t * pencilPoint A B t =
      pencilPoint (A*A) (B*B) t - (t*(1-t)) • ((A-B)*(A-B)) := by
  simp only [pencilPoint,add_mul,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem pencil_kinetic (A B G L : Op I)
    (ra : L-1 ≤ hermPart (G*A)) (rb : L-1 ≤ hermPart (G*B))
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    L-1 ≤ hermPart (G*pencilPoint A B t) := by
  have r := add_le_add (smul_le_smul_of_nonneg_left ra (sub_nonneg.mpr hi))
    (smul_le_smul_of_nonneg_left rb lo)
  convert! r using 1
  · module
  simp only [pencilPoint,hermPart,mul_add,Matrix.mul_smul,star_add,star_smul,star_trivial]
  module

theorem pencil_young (H G : Op I) (hs : IsSelfAdjoint H) (gsa : IsSelfAdjoint G)
    (gs : G*G=1) :
    (1/2:ℝ) • hermPart (G*H) ≤ (1/8:ℝ) • (1:Op I) + (1/2:ℝ) • (H*H) := by
  apply sub_nonneg.mp
  refine (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    (star_mul_self_nonneg (H-(1/2:ℝ) • G))).trans_eq ?_
  simp only [hermPart,star_sub,star_smul,star_trivial,star_mul,hs.star_eq,gsa.star_eq,
    sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,gs]
  module

theorem pencil_gap (A B G L : Op I) (sa : IsSelfAdjoint A) (sb : IsSelfAdjoint B)
    (gsa : IsSelfAdjoint G) (gs : G*G=1)
    (a : (4/5:ℝ) • (1:Op I) ≤ A*A) (b : (4/5:ℝ) • (1:Op I) ≤ B*B)
    (ra : L-1 ≤ hermPart (G*A)) (rb : L-1 ≤ hermPart (G*B))
    (δ : (A-B)*(A-B) ≤ (2:ℝ) • L)
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (7/60:ℝ) • (1:Op I) ≤ pencilPoint A B t * pencilPoint A B t := by
  let H := pencilPoint A B t
  have e : (4/5:ℝ) • (1:Op I) ≤ pencilPoint (A*A) (B*B) t := by
    refine le_trans (le_of_eq ?_) (add_le_add
      (smul_le_smul_of_nonneg_left a (sub_nonneg.mpr hi))
      (smul_le_smul_of_nonneg_left b lo))
    module
  have d : 0 ≤ (A-B)*(A-B) := by
    simpa only [(sa.sub sb).star_eq] using star_mul_self_nonneg (A-B)
  have q : (t*(1-t)) • ((A-B)*(A-B)) ≤ (1/2:ℝ) • L := by
    have head := smul_le_smul_of_nonneg_right
      (show t*(1-t) ≤ 1/4 by nlinarith [sq_nonneg (t-1/2)]) d
    exact head.trans ((smul_le_smul_of_nonneg_left δ (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq
      (by module))
  have bound : (4/5:ℝ) • (1:Op I) - (1/2:ℝ) • L ≤ H*H := by
    rw [show H = pencilPoint A B t from rfl,pencil_square]
    exact sub_le_sub e q
  have r : (1/2:ℝ) • (L-1) ≤ (1/8:ℝ) • (1:Op I) + (1/2:ℝ) • (H*H) :=
    (smul_le_smul_of_nonneg_left (pencil_kinetic A B G L ra rb t lo hi)
      (by norm_num : (0:ℝ) ≤ 1/2)).trans (pencil_young H G (pencil_self A B sa sb t) gsa gs)
  change _ ≤ H*H
  apply sub_nonneg.mp
  refine (smul_nonneg (by norm_num : (0:ℝ) ≤ 2/3)
    (sub_nonneg.mpr (add_le_add bound r))).trans_eq ?_
  module

#print axioms pencil_self
#print axioms pencil_norm
#print axioms pencil_square
#print axioms pencil_kinetic
#print axioms pencil_young
#print axioms pencil_gap
end Actual1655.EvenFlux
