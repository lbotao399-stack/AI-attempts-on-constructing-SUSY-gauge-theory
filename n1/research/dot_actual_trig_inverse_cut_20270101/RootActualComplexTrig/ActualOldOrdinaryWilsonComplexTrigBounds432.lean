import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! Absolute small-imaginary Taylor price for actual Wilson sin/cos.
Direct exponential remainder avoids an unregistered complex uniform
Hessian input. |y|≤1, actual cos change ≤y²+2|x||y| and sin
change ≤3|y|, with exact complex real coordinate conventions. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryHyperbolicSmall432(y:ℝ)(hy:|y|≤1):
    |Real.cosh y-1|≤y^2 ∧ |Real.sinh y|≤2*|y|:=by
  have hp:=Real.abs_exp_sub_one_sub_id_le hy
  have hm:=Real.abs_exp_sub_one_sub_id_le (x:=-y) (by simpa using hy)
  have h2:y^2≤|y|:=by
    rw [←sq_abs]
    nlinarith [abs_nonneg y,mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hy)]
  have hC:Real.cosh y-1=((Real.exp y-1-y)+(Real.exp (-y)-1-(-y)))/2:=by
    rw [Real.cosh_eq]
    ring
  have hS:Real.sinh y=((Real.exp y-1-y)-(Real.exp (-y)-1-(-y)))/2+y:=by
    rw [Real.sinh_eq]
    ring
  constructor
  · rw [hC,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    calc
      _≤(|Real.exp y-1-y|+|Real.exp (-y)-1-(-y)|)/2:=div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _≤_:=by nlinarith
  · rw [hS]
    calc
      _≤|((Real.exp y-1-y)-(Real.exp (-y)-1-(-y)))/2|+|y|:=abs_add_le _ _
      _≤(|Real.exp y-1-y|+|Real.exp (-y)-1-(-y)|)/2+|y|:=by
        rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
        exact add_le_add_left (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)) _
      _≤_:=by nlinarith

theorem actualOldOrdinaryWilsonCosComplexChange432(x y:ℝ)(hy:|y|≤1):
    ‖Complex.cos ((x:ℂ)+(y:ℂ)*Complex.I)-(Real.cos x:ℂ)‖≤y^2+2 * |x| * |y|:=by
  have h:=actualOldOrdinaryHyperbolicSmall432 y hy
  have he:Complex.cos ((x:ℂ)+(y:ℂ)*Complex.I)-(Real.cos x:ℂ)=
    (Real.cos x:ℂ)*((Real.cosh y:ℂ)-1)-(Real.sin x:ℂ)*(Real.sinh y:ℂ)*Complex.I:=by
    rw [Complex.cos_add,Complex.cos_mul_I,Complex.sin_mul_I]
    simp only [Complex.ofReal_cos,Complex.ofReal_cosh,Complex.ofReal_sin,Complex.ofReal_sinh]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hn : ‖(Real.cosh y:ℂ)-1‖ = |Real.cosh y-1| := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simp only [norm_mul,Complex.norm_I,mul_one,hn,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤1*y^2+|x| *(2*|y|):=
      add_le_add (mul_le_mul (Real.abs_cos_le_one x) h.1 (abs_nonneg _) (by norm_num))
        (mul_le_mul Real.abs_sin_le_abs h.2 (abs_nonneg _) (abs_nonneg _))
    _=_:=by ring

theorem actualOldOrdinaryWilsonSinComplexChange432(x y:ℝ)(hy:|y|≤1):
    ‖Complex.sin ((x:ℂ)+(y:ℂ)*Complex.I)-(Real.sin x:ℂ)‖≤3*|y|:=by
  have h:=actualOldOrdinaryHyperbolicSmall432 y hy
  have he:Complex.sin ((x:ℂ)+(y:ℂ)*Complex.I)-(Real.sin x:ℂ)=
    (Real.sin x:ℂ)*((Real.cosh y:ℂ)-1)+(Real.cos x:ℂ)*(Real.sinh y:ℂ)*Complex.I:=by
    rw [Complex.sin_add,Complex.cos_mul_I,Complex.sin_mul_I]
    simp only [Complex.ofReal_cos,Complex.ofReal_cosh,Complex.ofReal_sin,Complex.ofReal_sinh]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hn : ‖(Real.cosh y:ℂ)-1‖ = |Real.cosh y-1| := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simp only [norm_mul,Complex.norm_I,mul_one,hn,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤1*y^2+1*(2*|y|):=
      add_le_add (mul_le_mul (Real.abs_sin_le_one x) h.1 (abs_nonneg _) (by norm_num))
        (mul_le_mul (Real.abs_cos_le_one x) h.2 (abs_nonneg _) (by norm_num))
    _≤_:=by
      rw [←sq_abs]
      nlinarith [abs_nonneg y,mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hy)]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryHyperbolicSmall432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonCosComplexChange432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonSinComplexChange432
