import ChargeLimit.SpinShear

/-! Real boosts along coordinate 2. Rapidity has the sign dictated
by the article's hat map x₃ − σ·x. -/
noncomputable section
open Paper Complex Matrix
namespace ChargeLimit.Wedge
open Physical Frames

def boost (t : ℝ) : Spin :=
  Vacua.boost (Real.exp (t/2)) (ofReal_ne_zero.mpr (Real.exp_pos _).ne')

lemma boost_diag (t : ℝ) :
    (boost t).val = !![(Real.exp (t/2):ℂ),0;0,(Real.exp (-(t/2)):ℂ)] := by
  rw [Real.exp_neg,ofReal_inv]
  rfl

lemma boost_add (s t : ℝ) : boost (s+t) = boost s * boost t := by
  apply Subtype.ext
  change (boost _).val = (boost s).val * (boost t).val
  rw [boost_diag,boost_diag,boost_diag,add_div,neg_add,Real.exp_add,Real.exp_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

@[simp] lemma boost_zero : boost 0 = 1 := by
  apply Subtype.ext
  rw [boost_diag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma boost_neg (t : ℝ) : boost (-t) = (boost t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← boost_add,neg_add_cancel,boost_zero])

lemma boost_continuous : Continuous boost := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous fun t => (boost t).val i j
  simp_rw [boost_diag]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

def realAction (t : ℝ) (x : X) : X := WithLp.toLp 2
  ![x 0,x 1,Real.cosh t * x 2 - Real.sinh t * x 3,
    Real.cosh t * x 3 - Real.sinh t * x 2]

lemma hat_form (x : Fin 4 → ℝ) :
    Paper.hat x = !![(x 3:ℂ)-x 2,-(x 0:ℂ)+I*x 1;
      -(x 0:ℂ)-I*x 1,(x 3:ℂ)+x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Paper.hat,metric,sigma,pauli,Fin.sum_univ_four] <;> ring

lemma boost_action (t : ℝ) (x : X) : L (boost t) x = realAction t x := by
  apply WithLp.ofLp_injective
  apply hat_injective
  rw [L_apply,test_lorentz,hat_form,hat_form,boost_diag]
  have h1 : Real.exp t = Real.exp (t/2) * Real.exp (t/2) := by rw [← Real.exp_add,add_halves]
  have h2 : Real.exp (-t) = Real.exp (-(t/2)) * Real.exp (-(t/2)) := by
    rw [← Real.exp_add,← neg_add,add_halves]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realAction,Matrix.mul_apply,Fin.sum_univ_two,Real.cosh_eq,Real.sinh_eq,
      h1,h2,Real.exp_neg,-Complex.ofReal_exp] <;>
    field_simp <;> ring

end ChargeLimit.Wedge
