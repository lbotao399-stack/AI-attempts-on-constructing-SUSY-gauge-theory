import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace OriginalActualPrincipalFilter
open Real
noncomputable section

def centeredBoxRatio (M : ℕ) (q : ℝ) : ℝ :=
  if Real.sin (q/2)=0 then 1
  else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

theorem actualBox_even (M:ℕ)(q:ℝ):
    centeredBoxRatio M (-q)=centeredBoxRatio M q:=by
  unfold centeredBoxRatio
  rw [show -q/2= -(q/2) by ring,Real.sin_neg]
  by_cases h:Real.sin (q/2)=0
  · simp [h]
  · rw [if_neg (neg_ne_zero.mpr h),if_neg h]
    rw [show (M:ℝ)*(-q)/2= -((M:ℝ)*q/2) by ring,Real.sin_neg]
    ring

theorem actualPrincipalBox_lower (M:ℕ)(hM:0<M)(q:ℝ)
    (hq:0≤q)(hp:(M:ℝ)*q/2≤Real.pi/2):
    2/Real.pi≤centeredBoxRatio M q:=by
  have hm:(M:ℝ)≥1:=by exact_mod_cast hM
  by_cases h0:q=0
  · have hpi:2≤Real.pi:=Real.two_le_pi
    simp [h0,centeredBoxRatio]
    exact (div_le_iff₀ Real.pi_pos).2 (by linarith)
  · have hq':0<q:=lt_of_le_of_ne hq (Ne.symm h0)
    have hy:0<(M:ℝ)*q/2:=by positivity
    have hs:0<Real.sin (q/2):=Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    unfold centeredBoxRatio
    rw [if_neg hs.ne']
    apply (le_div_iff₀ (by positivity)).2
    have hd:(M:ℝ)*Real.sin (q/2)≤(M:ℝ)*q/2:=by
      nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le (show 0≤q/2 by positivity)) (by positivity : 0≤(M:ℝ))]
    exact le_trans (mul_le_mul_of_nonneg_left hd (by positivity)) (Real.mul_le_sin hy.le hp)

theorem actualPrincipalBox_quadratic (M:ℕ)(hM:0<M)(q:ℝ)
    (hq:0≤q)(hp:(M:ℝ)*q/2≤Real.pi/2):
    1-((M:ℝ)*q/2)^2/6≤centeredBoxRatio M q:=by
  have hm:(M:ℝ)≥1:=by exact_mod_cast hM
  by_cases h0:q=0
  · simp [h0,centeredBoxRatio]
  · have hq':0<q:=lt_of_le_of_ne hq (Ne.symm h0)
    have hy:0<(M:ℝ)*q/2:=by positivity
    have hs:0<Real.sin (q/2):=Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    unfold centeredBoxRatio
    rw [if_neg hs.ne']
    apply (le_div_iff₀ (by positivity)).2
    have hd:(M:ℝ)*Real.sin (q/2)≤(M:ℝ)*q/2:=by
      nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le (show 0≤q/2 by positivity)) (by positivity : 0≤(M:ℝ))]
    have hcoef:0≤1-((M:ℝ)*q/2)^2/6:=by
      have hylt:(M:ℝ)*q/2≤2:=by linarith [Real.pi_lt_four]
      nlinarith [sq_nonneg ((M:ℝ)*q/2),
        mul_nonneg (sub_nonneg.mpr hylt) (show 0≤2+(M:ℝ)*q/2 by positivity)]
    calc
      _≤(1-((M:ℝ)*q/2)^2/6)*((M:ℝ)*q/2):=mul_le_mul_of_nonneg_left hd hcoef
      _=(M:ℝ)*q/2-((M:ℝ)*q/2)^3/6:=by ring
      _≤_:=Real.sin_ge_sub_cube hy.le

end
end OriginalActualPrincipalFilter

namespace OriginalActualPrincipalFilter
open Real
noncomputable section

theorem actualBox_absArgument (M:ℕ)(q:ℝ):
    centeredBoxRatio M q=centeredBoxRatio M |q|:=by
  by_cases h:0≤q
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),actualBox_even]

theorem actualExp_le_one_sub (d:ℝ)(hd:0≤d)(hhalf:d≤1/2):
    Real.exp (-2*d)≤1-d:=by
  have hp:0<1+2*d:=by linarith
  calc
    _=1/Real.exp (2*d):=by rw [show -2*d= -(2*d) by ring,Real.exp_neg,one_div]
    _≤1/(1+2*d):=one_div_le_one_div_of_le hp (by linarith [Real.add_one_le_exp (2*d)])
    _≤_ := (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg hd (show 0≤1-2*d by linarith)])

theorem actualPrincipalBox_exp (M:ℕ)(hM:0<M)(q:ℝ)(k:ℕ)(hk:0<k)
    (h:(M:ℝ)*|q|/2≤2/(3:ℝ)^k)
    (hp:(M:ℝ)*|q|/2≤Real.pi/2):
    Real.exp (-2/(9:ℝ)^k)≤centeredBoxRatio M q:=by
  rw [actualBox_absArgument]
  have hd:0≤1/(9:ℝ)^k:=by positivity
  have hhalf:1/(9:ℝ)^k≤1/2:=by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    calc
      2≤(9:ℝ)^1:=by norm_num
      _≤_:=pow_le_pow_right₀ (by norm_num) hk
  have hsq:((M:ℝ)*|q|/2)^2≤(2/(3:ℝ)^k)^2:=
    pow_le_pow_left₀ (by positivity) h 2
  have hprice:((M:ℝ)*|q|/2)^2/6≤1/(9:ℝ)^k:=by
    have he: (2/(3:ℝ)^k)^2=4/(9:ℝ)^k:=by
      rw [div_pow,←pow_mul,show k*2=2*k by omega,pow_mul]
      norm_num
    rw [he,show 4/(9:ℝ)^k=4*(1/(9:ℝ)^k) by ring] at hsq
    linarith
  calc
    _=Real.exp (-2*(1/(9:ℝ)^k)):=by congr 1;ring
    _≤1-1/(9:ℝ)^k:=actualExp_le_one_sub _ hd hhalf
    _≤1-((M:ℝ)*|q|/2)^2/6:=by linarith
    _≤_:=actualPrincipalBox_quadratic M hM _ (abs_nonneg _) hp

end
end OriginalActualPrincipalFilter
#print axioms OriginalActualPrincipalFilter.actualBox_absArgument
#print axioms OriginalActualPrincipalFilter.actualExp_le_one_sub
#print axioms OriginalActualPrincipalFilter.actualPrincipalBox_exp
