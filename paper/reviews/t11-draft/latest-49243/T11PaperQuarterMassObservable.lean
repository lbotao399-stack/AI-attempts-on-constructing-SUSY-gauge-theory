-- On the author's assembled tree, place T11PaperBlocksQuarter.lean at Paper/T11BlocksQuarter.lean.
import Paper.T11BlocksQuarter

/-! Proposed exact oddness of same-chirality quadratic observables on the NEW doubled
Theory. This is not the local effective-action mass-coordinate theorem; that uses
actual occupied Neutral in the separate draft. Target v4.32 replay required. -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

private def chiralityEntry (p : Component N) : ℂ :=
    if p.2.1.val < 2 then 1 else -1

lemma five_diagonal_quarter : (onSpin gammaFive : FieldOp N)=diagonal chiralityEntry := by
  ext ⟨x,s,a⟩ ⟨y,u,b⟩
  by_cases hx : x=y <;> by_cases ha : a=b <;> fin_cases s <;> fin_cases u <;>
    simp [onSpin,gammaFive,chiralityEntry,Matrix.diagonal_apply,Matrix.one_apply,Prod.ext_iff,hx,ha]

/-- At the site-averaged field the quarter-turn really is iγ₅, unlike the raw
field-dependent Majorana generator γ₅(1−D). -/
theorem siteRotation_quarter : siteRotation (N:=N) (Real.pi/2) =
    Complex.I • (onSpin gammaFive : FieldOp N) := by
  have h : ((I * ((Real.pi / 2 : ℝ) : ℂ)) •
      diagonal (chiralityEntry (N:=N))) =
      diagonal (fun p => I * ((Real.pi / 2 : ℝ) : ℂ) * chiralityEntry p) := by
    ext p q; by_cases hp : p=q <;> simp [Matrix.diagonal_apply,hp,Matrix.smul_apply,smul_eq_mul]
  unfold siteRotation
  rw [five_diagonal_quarter,h,Matrix.exp_diagonal]
  ext p q
  by_cases he : p=q
  · subst q
    simp only [Matrix.diagonal_apply,if_pos rfl,Matrix.smul_apply,smul_eq_mul,Pi.coe_exp]
    rw [← Complex.exp_eq_exp_ℂ]
    by_cases hp : p.2.1.val < 2
    · simp only [chiralityEntry,hp,if_true,mul_one]
      rw [show I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ)*I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    · simp only [chiralityEntry,hp,if_false,mul_neg,mul_one]
      rw [show -(I * ((Real.pi / 2 : ℝ) : ℂ)) = (-Real.pi / 2 : ℂ)*I by push_cast; ring,
        Complex.exp_neg_pi_div_two_mul_I]
  · simp [Matrix.diagonal_apply,he]

/-- Any quadratic form with same-chirality matrix entries is quarter-odd. The
condition is fulfilled by the two uniform mass matrices C P± (and fixed
site-local variants). -/
theorem quarter_form_odd (M : FieldOp N)
    (hM : (onSpin gammaFive : FieldOp N)*M=M*onSpin gammaFive) :
    subst (siteRotation (N:=N) (Real.pi/2)) (form M) = -form M := by
  have ht : (onSpin gammaFive : FieldOp N)ᵀ=onSpin gammaFive := by rw [spin_transpose,five_transpose]
  have hsq : (onSpin gammaFive : FieldOp N)*onSpin gammaFive=1 := by rw [spin_mul,five_sq,spin_one]
  have hR : (siteRotation (N:=N) (Real.pi/2))ᵀ*M*siteRotation (N:=N) (Real.pi/2) = -M := by
    rw [siteRotation_quarter,transpose_smul,ht,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,hM,mul_assoc,hsq,mul_one,neg_one_smul]
  rw [subst_form,hR]
  unfold form
  simp [Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib,smul_neg]

/-- Exact vanishing of a same-chirality quadratic insertion on any actual blocked
NEW Theory, not a claim about a coefficient of an unproved effective logarithm. -/
theorem blocks_same_chirality_quadratic_zero (k : ℕ) (T : Theory (fine N k))
    (hT : T.QuarterInvariant) (M : FieldOp N)
    (hM : (onSpin gammaFive : FieldOp N)*M=M*onSpin gammaFive) :
    (T.blocks k).value (fun _ => form M)=0 := by
  apply quarter_odd_vanish (T.blocks k) (blocks_quarter_invariant k T hT) _ (tame_const _)
  intro U
  exact quarter_form_odd M hM

end
end Paper
