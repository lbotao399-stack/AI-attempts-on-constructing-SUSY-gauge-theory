import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! Literal original centered box ratio and its finite probability Fourier
expression, including the sin(q/2)=0 branch. -/
namespace OriginalActualBoxProbability
open scoped BigOperators
open Complex
noncomputable section

def centeredBoxRatio (M : ℕ) (q : ℝ) : ℝ :=
  if Real.sin (q/2)=0 then 1
  else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

def rawBox (M:ℕ)(q:ℝ):ℂ :=
  (∑ k ∈ Finset.range M, Complex.exp (I*(q:ℂ))^k)/(M:ℂ)

theorem actualBoxNorm (M:ℕ)(hM:0<M)(q:ℝ):
    ‖rawBox M q‖=|centeredBoxRatio M q| := by
  have hm:(M:ℝ)>0:=by exact_mod_cast hM
  have he (k:ℕ):Complex.exp (I*(q:ℂ))^k =
      Complex.exp (I*((k:ℝ)*q:ℝ)):=by
    rw [←Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  unfold rawBox centeredBoxRatio
  by_cases h:Real.sin (q/2)=0
  · have hx:Complex.exp (I*(q:ℂ))=1:=by
      have hh:=Complex.norm_exp_I_mul_ofReal_sub_one q
      rw [h,mul_zero,norm_zero,norm_eq_zero,sub_eq_zero] at hh
      exact hh
    simp [h,hx,show (M:ℂ)≠0 by exact_mod_cast hM.ne']
  · rw [if_neg h,norm_div,Complex.norm_natCast,abs_div,abs_mul,abs_of_pos hm]
    have hg:=congrArg norm (geom_sum_mul (Complex.exp (I*(q:ℂ))) M)
    rw [norm_mul,Complex.norm_exp_I_mul_ofReal_sub_one,he M,
      Complex.norm_exp_I_mul_ofReal_sub_one] at hg
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hg
    have ha:|Real.sin (q/2)|≠0:=abs_ne_zero.mpr h
    apply (div_eq_div_iff (ne_of_gt hm) (mul_ne_zero (ne_of_gt hm) ha)).2
    nlinarith [hg]

theorem actualBoxNorm_le (M:ℕ)(hM:0<M)(q:ℝ):
    |centeredBoxRatio M q|≤1:=by
  rw [←actualBoxNorm M hM q]
  unfold rawBox
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast hM : (0:ℝ)<M),one_mul]
  calc
    _≤∑ k ∈ Finset.range M, ‖Complex.exp (I*(q:ℂ))^k‖:=norm_sum_le _ _
    _ = _ := by simp [norm_pow, mul_comm I,Complex.norm_exp_ofReal_mul_I]

end
end OriginalActualBoxProbability
#print axioms OriginalActualBoxProbability.actualBoxNorm
#print axioms OriginalActualBoxProbability.actualBoxNorm_le
