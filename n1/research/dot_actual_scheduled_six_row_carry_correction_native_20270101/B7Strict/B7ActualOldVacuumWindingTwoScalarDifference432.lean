import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-! Literal two-scalar undivided comparison used in OA Vacuum energy zero
Lemma 2 (7a), independent of the original physical numerical supplier. -/
noncomputable section
namespace B7ActualOldWinding

theorem two_scalar_difference (Δ Δ' d d':ℂ)(A K ε σ:ℝ)
    (hA:‖Δ‖≤A)(hK:‖d'‖≤K)(he:‖d-d'‖≤ε)
    (hs:‖Δ'-Δ‖≤σ)(hσ:σ≤1):
    ‖Complex.exp Δ*d-Complex.exp Δ'*d'‖≤
      Real.exp A*(ε+2*σ*K) := by
  have hExp:‖Complex.exp Δ‖≤Real.exp A:=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hA)
  have hsmall:‖Δ'-Δ‖≤1:=hs.trans hσ
  have hg:‖Complex.exp (Δ'-Δ)-1‖≤2*σ:=
    (Complex.norm_exp_sub_one_le hsmall).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hDiff:‖Complex.exp Δ-Complex.exp Δ'‖≤Real.exp A*(2*σ):=by
    have hid:Complex.exp Δ-Complex.exp Δ'=Complex.exp Δ*(1-Complex.exp (Δ'-Δ)):=by
      rw [mul_sub,mul_one,←Complex.exp_add]
      congr 2
      ring
    rw [hid,norm_mul,norm_sub_rev]
    exact mul_le_mul hExp hg (norm_nonneg _) (Real.exp_pos _).le
  rw [show Complex.exp Δ*d-Complex.exp Δ'*d'=
      Complex.exp Δ*(d-d')+(Complex.exp Δ-Complex.exp Δ')*d' by ring]
  calc
    _≤‖Complex.exp Δ*(d-d')‖+‖(Complex.exp Δ-Complex.exp Δ')*d'‖:=norm_add_le _ _
    _≤Real.exp A*ε+(Real.exp A*(2*σ))*K:=by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul hExp he (norm_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul hDiff hK (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) ((norm_nonneg (Δ'-Δ)).trans hs))))
    _=_:=by ring

end B7ActualOldWinding
