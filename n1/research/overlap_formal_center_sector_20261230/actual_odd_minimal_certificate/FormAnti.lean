import FormWeyl
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cos_cos_lower (U V : Op I) (hu : U ∈ unitary (Op I)) (hv : V ∈ unitary (Op I)) :
    -(1:Op I) ≤ hermPart (hermPart U * hermPart V) := by
  have ok (X Y : Op I) (hx : X ∈ unitary (Op I)) (hy : Y ∈ unitary (Op I)) :
      0 ≤ 1 + hermPart (X*Y) := by
    simpa only [formPair,mul_one] using
      (formPair_range X 1 Y hx.1 (star_one _) (one_mul _) hy.1).1
  have s := add_nonneg (add_nonneg (ok U V hu hv) (ok U _ hu (Unitary.star_mem hv)))
    (add_nonneg (ok _ V (Unitary.star_mem hu) hv) (ok _ _ (Unitary.star_mem hu) (Unitary.star_mem hv)))
  apply sub_nonneg.mp
  refine (smul_nonneg (β:=Op I) (by norm_num : (0:ℝ) ≤ 1/4) s).trans_eq ?_
  simp only [hermPart,star_add,star_star,star_smul,star_trivial (1/2:ℝ),star_mul,
    Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add]
  module

theorem anticom_lower (W : WilsonFrame I) (i j : Axis)
    (hw : W.T i * W.T j = phaseQ • (W.T j * W.T i)) :
    -((1-Real.cos formTheta) • (1:Op I)) ≤ W.lap i * W.lap j + W.lap j * W.lap i := by
  let U := W.T i
  let M := W.lap j
  let eps := 1-Real.cos formTheta
  have hu : U ∈ unitary (Op I) := W.shiftU i
  have hm : 0 ≤ M := W.lap_nonneg j
  have conj : star U * M * U + U * M * star U =
      (2:ℝ) • M + (2*eps) • (1-M) := by
    have em : M = 1-hermPart (W.T j) := rfl
    rw [em,mul_sub,mul_one,sub_mul,hu.1,mul_sub,mul_one,sub_mul,hu.2]
    have rel := shifted_cos U (W.T j) hu hw
    unfold eps
    linear_combination (norm := module) -rel
  have pos := add_nonneg (star_left_conjugate_nonneg hm (U-1))
    (star_left_conjugate_nonneg hm (star U-1))
  have e : star (U-1) * M * (U-1) + star (star U-1) * M * (star U-1) =
      (2:ℝ) • (W.lap i * M + M * W.lap i + eps • (1-M)) := by
    rw [show W.lap i = 1-(1/2:ℝ) • (U+star U) from rfl]
    simp only [star_sub,star_one,star_star,sub_mul,mul_sub,one_mul,mul_one,
      Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add]
    linear_combination (norm := module) conj
  rw [e] at pos
  have p := smul_nonneg (β:=Op I) (by norm_num : (0:ℝ) ≤ 1/2) pos
  rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at p
  have ep : 0 ≤ eps := sub_nonneg.mpr (Real.cos_le_one _)
  apply sub_nonneg.mp
  refine (add_nonneg p (smul_nonneg ep hm)).trans_eq ?_
  change _ = W.lap i * M + M * W.lap i - -(eps • (1:Op I))
  module

#print axioms cos_cos_lower
#print axioms anticom_lower
end Actual1655.EvenFlux
