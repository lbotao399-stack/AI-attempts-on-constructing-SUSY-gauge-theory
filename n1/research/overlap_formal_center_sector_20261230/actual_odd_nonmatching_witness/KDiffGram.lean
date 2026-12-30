import ShiftDifference

/-! A Wilson increment for an almost commuting shear. The Gram correction
is the self-commutator of the shift difference, multiplied by one spin
projection. This estimate uses the operator norm of the commutator. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

theorem K_gram_step (G X : Op I) (s : star G = G) (sq : G*G = 1) (c : Commute G X) :
    let D := formGram X - X * star X
    formGram (-(1/2:ℝ) • (X + star X) + G * ((1/2:ℝ) • (X - star X))) - X * star X =
      (1/2:ℝ) • (D - G*D) := by
  let A := -(1/2:ℝ) • (X + star X)
  let B := (1/2:ℝ) • (X - star X)
  have e : star A = A := by simp [A,star_smul,star_add,add_comm]
  have f : star B = -B := by
    simp only [B,star_smul,star_trivial,star_sub,star_star]
    module
  have cg := c.star_star
  rw [s] at cg
  have ca : Commute A G := ((c.add_right cg).smul_right _).symm
  have cb : Commute B G := ((c.sub_right cg).smul_right _).symm
  have r : formGram (A + G*B) = A*A - B*B + G*(A*B-B*A) := by
    rw [formGram,star_add,e,star_mul,s,f,neg_mul,cb.eq]
    simp only [add_mul,mul_add,neg_mul,mul_sub,← mul_assoc A G,ca.eq]
    rw [← mul_assoc (G*B) G, mul_assoc G B G, cb.eq,← mul_assoc G G B,sq,one_mul]
    simp only [mul_assoc]
    abel
  have a : A*A - B*B = (1/2:ℝ) • (X*star X + formGram X) := by
    simp only [A,B,formGram,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,sub_mul,mul_sub]
    module
  have b : A*B - B*A = (1/2:ℝ) • (X*star X - formGram X) := by
    simp only [A,B,formGram,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,sub_mul,mul_sub]
    module
  dsimp only
  rw [r,a,b,Matrix.mul_smul,mul_sub,mul_sub]
  module

theorem K_gram_defect (U T : Op I) (unit : U ∈ unitary _) (v : T ∈ unitary _) :
    let X := U*T-T
    let E := star T * (U*T - T*U)
    X * star X = (2:ℝ) • (1-hermPart U) ∧ formGram X - X * star X = -(E+star E) := by
  dsimp only
  have a : (U*T-T)*star (U*T-T) = (2:ℝ) • (1-hermPart U) := by
    rw [show U*T-T = (U-1)*T by rw [sub_mul,one_mul],star_mul,
      ← mul_assoc,mul_assoc (U-1),v.2,mul_one]
    simp only [star_sub,star_one,sub_mul,mul_sub,one_mul,mul_one,unit.2,hermPart]
    module
  refine ⟨a,?_⟩
  rw [a]
  simp only [formGram,hermPart,star_sub,star_mul,star_star,sub_mul,mul_sub]
  rw [mul_assoc (star T) (star U) (U*T),← mul_assoc (star U) U T,
    unit.1,one_mul,v.1,← mul_assoc (star T) T,v.1,one_mul,
    mul_assoc (star U) (star T) T,v.1,mul_one]
  module

variable [Nonempty I]

theorem K_gram_bound (G X : Op I) (s : star G = G) (sq : G*G = 1) (c : Commute G X)
    (d : ‖formGram X - X * star X‖ ≤ 1/30) :
    formGram (-(1/2:ℝ) • (X + star X) + G * ((1/2:ℝ) • (X - star X))) ≤
      X * star X + (1/30:ℝ) • (1:Op I) := by
  let D := formGram X - X * star X
  have gn : ‖G‖ = 1 := CStarRing.norm_of_mem_unitary (show G ∈ unitary _ from
    ⟨by rw [s,sq],by rw [s,sq]⟩)
  have u : ‖G*D‖ ≤ 1/30 := (norm_mul_le _ _).trans (by rw [gn,one_mul]; exact d)
  have n : ‖(1/2:ℝ) • (D-G*D)‖ ≤ 1/30 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [show ‖D‖ ≤ 1/30 from d,u,norm_sub_le D (G*D)]
  rw [← sub_le_iff_le_add']
  refine (op_le_norm_one ((IsSelfAdjoint.star_mul_self _).sub
    (IsSelfAdjoint.mul_star_self _))).trans ?_
  rw [K_gram_step G X s sq c]
  exact smul_le_smul_of_nonneg_right n zero_le_one

theorem K_gram_switch (U T : Op I) (unit : U ∈ unitary _) (v : T ∈ unitary _)
    (comm : Switch U T (1/60)) :
    let X := U*T-T
    ‖formGram X - X * star X‖ ≤ 1/30 := by
  let E := star T * (U*T - T*U)
  have hn : ‖E‖ ≤ 1/60 := (norm_mul_le _ _).trans (by
    rw [norm_star,CStarRing.norm_of_mem_unitary v,one_mul]
    exact comm)
  dsimp only
  rw [(K_gram_defect U T unit v).2,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_star]
  change ‖E‖ + ‖E‖ ≤ 1/30
  linarith

#print axioms K_gram_step
#print axioms K_gram_defect
#print axioms K_gram_bound
#print axioms K_gram_switch
end Actual1655.EvenFlux
