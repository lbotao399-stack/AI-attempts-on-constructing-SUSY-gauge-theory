import OddCartan

/-! Hermitian parts and an exact square decomposition for the magnetic
plane spin penalty. Only the Hermitian part of U must commute with J. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

def hermPart (U : Op I) := (1/2:ℝ) • (U+star U)
def formPair (U J V : Op I) := 1 + hermPart (U*J*V)
def formGram (X : Op I) := star X * X

omit [DecidableEq I] in
theorem formGram_nonneg (X : Op I) : 0 ≤ formGram X :=
  star_mul_self_nonneg X

omit [DecidableEq I] in
theorem formGram_diff (X Y : Op I) :
    formGram (X-Y) = (2:ℝ) • (formGram X + formGram Y) - formGram (X+Y) := by
  simp only [formGram,star_sub,star_add,sub_mul,mul_sub,mul_add,add_mul]
  module

theorem formGram_iso (U X : Op I) (hu : star U * U = 1) :
    formGram (U * X) = formGram X := by
  rw [formGram,star_mul,mul_assoc,← mul_assoc (star U),hu,one_mul]
  rfl

theorem formGram_unit (U : Op I) (hu : star U * U = 1) :
    formGram (1+U) = (2:ℝ) • (1+hermPart U) ∧
    formGram (U-1) = (2:ℝ) • (1-hermPart U) := by
  constructor <;> simp only [formGram,hermPart,star_add,star_sub,star_one,add_mul,
    sub_mul,mul_add,mul_sub,mul_one,one_mul,hu] <;> module

theorem formPair_unit (U J V : Op I) (hu : star U * U = 1) (hj : star J = J)
    (hs : J * J = 1) (hv : star V * V = 1) :
    star (U * J * V) * (U * J * V) = 1 := by
  rw [mul_assoc]
  change formGram (U * (J * V)) = 1
  rw [formGram_iso U _ hu,formGram_iso J _ (by rw [hj,hs])]
  exact hv

theorem formPair_range (U J V : Op I) (hu : star U * U = 1) (hj : star J = J)
    (hs : J * J = 1) (hv : star V * V = 1) :
    0 ≤ formPair U J V ∧ formPair U J V ≤ (2:ℝ) • (1:Op I) := by
  obtain ⟨a,b⟩ := formGram_unit _ (formPair_unit U J V hu hj hs hv)
  constructor
  · have h := smul_nonneg (β:=Op I) (b₁:=formGram (1+U*J*V)) (by norm_num : (0:ℝ) ≤ 1/2) (formGram_nonneg (1+U*J*V))
    rwa [a,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at h
  apply sub_nonneg.mp
  have h := smul_nonneg (β:=Op I) (b₁:=formGram (U*J*V-1)) (by norm_num : (0:ℝ) ≤ 1/2) (formGram_nonneg (U*J*V-1))
  rw [b,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at h
  exact h.trans_eq (by unfold formPair; module)

theorem spin_pair_le (U J V : Op I) (hu : star U * U = 1) (hj : star J = J)
    (hs : J * J = 1) (hv : star V * V = 1) (hc : Commute J (hermPart U)) :
    (1/2:ℝ) • (1+J) - (2:ℝ) • ((1-hermPart U)+(1-hermPart V)) ≤ formPair U J V := by
  let A := 1 + U * J * V
  let E := (U-1) * J
  let F := U * (J * (V-1))
  have ju : star J * J = 1 := by rw [hj,hs]
  have gA : formGram A = (2:ℝ) • formPair U J V :=
    (formGram_unit _ (formPair_unit U J V hu hj hs hv)).1
  have gE : formGram E = (2:ℝ) • (1-hermPart U) := by
    have e : formGram E = J * formGram (U-1) * J := by
      rw [show E = (U-1)*J from rfl,formGram,formGram,star_mul,hj]
      simp only [mul_assoc]
    rw [e,(formGram_unit U hu).2,Matrix.mul_smul,Matrix.smul_mul,
      mul_sub,mul_one,sub_mul,hs,hc.eq,mul_assoc,hs,mul_one]
  have gF : formGram F = (2:ℝ) • (1-hermPart V) := by
    unfold F
    rw [formGram_iso U _ hu,formGram_iso J _ ju,(formGram_unit V hv).2]
  have total : A-(E+F) = 1+J := by
    simp only [A,E,F,sub_mul,mul_sub,one_mul,mul_one,mul_assoc]
    abel
  have gJ : formGram (1+J) = (2:ℝ) • (1+J) := by
    rw [(formGram_unit J ju).1,hermPart,hj]
    module
  have eq : formPair U J V - ((1/2:ℝ) • (1+J) -
      (2:ℝ) • ((1-hermPart U)+(1-hermPart V))) =
      (1/4:ℝ) • (formGram (A+(E+F)) + (2:ℝ) • formGram (E-F)) := by
    have rel := formGram_diff A (E+F)
    rw [total,gJ] at rel
    rw [show formGram (A+(E+F)) =
      (2:ℝ) • (formGram A + formGram (E+F)) - (2:ℝ) • (1+J) from
      (by rw [eq_sub_iff_add_eq,add_comm]; exact eq_sub_iff_add_eq.mp rel),formGram_diff,gA,gE,gF]
    module
  apply sub_nonneg.mp
  rw [eq]
  exact smul_nonneg (by norm_num) (add_nonneg (formGram_nonneg _)
    (smul_nonneg (by norm_num) (formGram_nonneg _)))

#print axioms formGram_nonneg
#print axioms formGram_diff
#print axioms formGram_iso
#print axioms formGram_unit
#print axioms formPair_unit
#print axioms formPair_range
#print axioms spin_pair_le
end Actual1655.EvenFlux
