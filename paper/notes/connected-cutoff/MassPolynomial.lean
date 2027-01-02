import MinorOverlap

/-! # Polynomial dependence of the normalized gluino integral on the mass

Use the signed permutation expansion of the original Pfaffian. Its constant
denominator fixes the orientation at mass one. Taking real parts coefficient
by coefficient gives a real polynomial on the entire real mass axis.
-/
namespace Paper.Occupied
open Polynomial Equiv
noncomputable section

private theorem affine_pfaffian_polynomial {ι n : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι × Bool ≃ n) (A B : Matrix n n ℂ) :
    ∃ Q : Polynomial ℂ, ∀ m : ℝ, Q.eval (m:ℂ) =
      pfaffian e (m • A + (1-m) • B) := by
  let entry := fun i j => X * C (A i j) + (1-X) * C (B i j)
  refine ⟨∑ s : Perm (ι × Bool), C ((Perm.sign s : ℤ) : ℂ) *
    ∏ i, entry (e (s (i,false))) (e (s (i,true))), fun m => ?_⟩
  simp only [pfaffian,eval_finsetSum,eval_mul,eval_C,eval_prod,entry,
    eval_add,eval_X,eval_sub,eval_one,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]

private theorem real_part_polynomial (Q : Polynomial ℂ) :
    ∃ P : Polynomial ℝ, ∀ m : ℝ, P.eval m = (Q.eval (m:ℂ)).re := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,fun m => by rw [eval_add,hP,hQ,eval_add,Complex.add_re]⟩
  | monomial k a =>
    refine ⟨monomial k a.re,fun m => ?_⟩
    rw [eval_monomial,eval_monomial,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

/-- The real part is polynomial even before imposing regularity. -/
theorem mass_polynomial :
    ∃ P : Polynomial ℝ, P.eval 1 = 1 ∧
      ∀ m : ℝ, P.eval m = (gluinoIntegral cut U m 0).re := by
  obtain ⟨Q,hQ⟩ := affine_pfaffian_polynomial (pairs N) (onSpin chargeConj)
    (onSpin chargeConj * overlap cut U)
  obtain ⟨P,hP⟩ := real_part_polynomial (Q * C (pfaffian (pairs N) (onSpin chargeConj))⁻¹)
  have he (m : ℝ) : P.eval m = (gluinoIntegral cut U m 0).re := by
    rw [hP,eval_mul,eval_C,hQ,gluinoIntegral,add_zero,div_eq_mul_inv,massive,
      mul_add,mul_smul_comm,mul_smul_comm,mul_one]
  refine ⟨P,?_,he⟩
  rw [he,gluinoIntegral,massive_one,mul_one,add_zero,div_self charge_ne,Complex.one_re]

/-- On a regular background this same polynomial gives the full integral. -/
theorem mass_polynomial_regular (h : Regular U) :
    ∃ P : Polynomial ℝ, P.eval 1 = 1 ∧
      ∀ m : ℝ, Complex.ofReal (P.eval m) = gluinoIntegral cut U m 0 := by
  obtain ⟨P,h1,hP⟩ := mass_polynomial cut U
  refine ⟨P,h1,fun m => ?_⟩
  rw [hP,Complex.conj_eq_iff_re.mp (gluino_real cut U h m)]

end
end Paper.Occupied
#print axioms Paper.Occupied.mass_polynomial
#print axioms Paper.Occupied.mass_polynomial_regular
