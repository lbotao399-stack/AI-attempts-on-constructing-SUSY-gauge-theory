import FormProduct

/-! Exact signed magnetic pair contribution to the Wilson square. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 220000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem phaseZ_smul (X : Op I) :
    -(phaseZ • X) = formTan • (Complex.I • X) := by
  rw [phaseZ,neg_mul,neg_smul,neg_neg,mul_smul,Complex.coe_smul]

omit [Fintype I] [DecidableEq I] in
theorem iphaseZ_smul (X : Op I) : Complex.I • (phaseZ • X) = formTan • X := by
  rw [smul_smul,phaseZ,mul_left_comm,Complex.I_mul_I,neg_mul_neg,mul_one,Complex.coe_smul]

omit [Fintype I] [DecidableEq I] in
theorem form_scale (X Y : Op I) :
    formTan • X = formA • ((1/2:ℝ) • (X - formTan • Y)) +
       (formA*formTan) • ((1/2:ℝ) • Y) := by
  unfold formA
  module

theorem form_lower (L B C : Op I)
    (low : -((1-Real.cos formTheta) • (1:Op I)) ≤ L) (cap : -(1:Op I) ≤ C) :
    formA • (1+B) - (formB/2) • (1:Op I) ≤ L + (formA • B + (formA*formTan) • C) := by
  have a : 0 ≤ formA := by linarith [formA_bounds.1]
  have t : 0 ≤ formTan := by unfold formA at a; linarith
  have u := smul_le_smul_of_nonneg_left cap (mul_nonneg a t)
  refine le_trans ?_ (add_le_add low (add_le_add le_rfl u))
  exact le_of_eq (by unfold formB; module)

variable (W : WilsonFrame I) (i j : Axis)

theorem plane_identity (ne : i ≠ j)
    (hw : W.T i * W.T j = phaseQ • (W.T j * W.T i)) :
    star (W.inc i) * W.inc j + star (W.inc j) * W.inc i =
      W.lap i * W.lap j + W.lap j * W.lap i +
        (formA • hermPart (topU W i * planeJ W i j * topV W j) +
         (formA*formTan) • hermPart (planeC W i * planeC W j)) := by
  have rules := spin_rules W i j hw
  dsimp only at rules
  unfold planeC
  obtain ⟨p,q,r⟩ := rules
  rw [spin_terms W i j ne,spin_hermitian W i j ne]
  unfold planeC
  apply congrArg (fun X => W.lap i * W.lap j + W.lap j * W.lap i + X)
  rw [p,q,r,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    ← smul_sub,← smul_sub]
  have k :
      W.gamma i * ((1-W.lap i)*W.diff j + W.diff j*(1-W.lap i))
      - W.gamma j * (W.diff i*(1-W.lap j)+(1-W.lap j)*W.diff i)
      - W.gamma i * W.gamma j * ((1-W.lap i)*(1-W.lap j)+(1-W.lap j)*(1-W.lap i)) =
      -planeK W i j := by unfold planeK planeC; abel
  rw [k,smul_neg,phaseZ_smul,smul_sub Complex.I,iphaseZ_smul,
    hermPart,star_mul,star_sub,star_sub,star_one,(W.lap_sa i).star_eq,(W.lap_sa j).star_eq]
  exact form_scale _ _

theorem plane_correction (ne : i ≠ j)
    (hw : W.T i * W.T j = Complex.exp (-(formTheta:ℂ)*Complex.I) • (W.T j * W.T i)) :
    formA • formPair (topU W i) (planeJ W i j) (topV W j) -
      (formB/2) • (1:Op I) ≤ star (W.inc i) * W.inc j + star (W.inc j) * W.inc i := by
  have c (k : Axis) : planeC W k = hermPart (W.T k) := by
    rw [planeC,WilsonFrame.lap,sub_sub_cancel]
    rfl
  rw [plane_identity W i j ne hw,formPair,c,c]
  exact form_lower _ _ _ (anticom_lower W i j hw) (cos_cos_lower _ _ (W.shiftU i) (W.shiftU j))

#print axioms phaseZ_smul
#print axioms iphaseZ_smul
#print axioms form_scale
#print axioms form_lower
#print axioms plane_identity
#print axioms plane_correction
end Actual1655.EvenFlux
