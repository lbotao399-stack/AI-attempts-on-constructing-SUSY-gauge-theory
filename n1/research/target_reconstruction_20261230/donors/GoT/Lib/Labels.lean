import GoT.Lib.Terms

/-! # Lemmas on labels, from the statement review -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

namespace GoT

variable {T : Theory}

/-- lift of `lor` to smooth vectors -/
def lo (T : Theory) (A : SL2) : Module.End ℂ T.U.smooth where
  toFun v := ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

theorem lorentz_inv (A : SL2) (x : E4) : lorentz A⁻¹ (lorentz A x) = x := by
  have mi : Function.Injective mink := by
    intro x y e
    have a := congrFun (congrFun e 0) 0
    have b := congrFun (congrFun e 0) 1
    have c := congrFun (congrFun e 1) 1
    simp [mink, pauli, Fin.sum_univ_four, Complex.ext_iff] at a b c
    ext i
    fin_cases i <;> simp <;> linarith
  apply mi
  rw [mink_lorentz, mink_lorentz]
  have k : (A⁻¹).1 * A.1 = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel A)
  have k' : A.1ᴴ * (A⁻¹).1ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, k, Matrix.conjTranspose_one]
  calc _ = ((A⁻¹).1 * A.1) * mink x * (A.1ᴴ * (A⁻¹).1ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [k, k']; simp

/-- pulled back test function -/
def pb (A : SL2) (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.ofLinear (lorentz A⁻¹) (lorentz A)
      (by ext1 x; exact lorentz_inv A x)
      (by ext1 x; have := lorentz_inv A⁻¹ x; rw [inv_inv] at this; exact this)).toContinuousLinearEquiv) f

/-! ## Adjoints -/

def cj (f : Test) : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

theorem cj_apply (f : Test) (x) : cj f x = conj (f x) := rfl

end GoT
