import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! Actual centered one-dimensional positive Gaussian eighth
moment, exact normalized variance. -/
namespace Step17Source.Occupied.Marked
open Real Set MeasureTheory
noncomputable section

theorem actualOldGammaNineHalf432:
    Real.Gamma (9/2)= (105/16)*Real.Gamma (1/2):=by
  rw [show (9/2:ℝ)=7/2+1 by norm_num,Real.Gamma_add_one (by norm_num: (7/2:ℝ)≠0),
    show (7/2:ℝ)=5/2+1 by norm_num,Real.Gamma_add_one (by norm_num: (5/2:ℝ)≠0),
    show (5/2:ℝ)=3/2+1 by norm_num,Real.Gamma_add_one (by norm_num: (3/2:ℝ)≠0),
    show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num: (1/2:ℝ)≠0)]
  ring

theorem actualOldPositiveGaussianEighthIntegral432 (b:ℝ)(hb:0<b):
    (∫ x : ℝ, x^8*Real.exp (-b*x^2))=(105/16)*b⁻¹^4*Real.sqrt (Real.pi/b):=by
  let f:=fun x:ℝ=>x^8*Real.exp (-b*x^2)
  have hf:Integrable f:=by
    simpa [f,Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num: (-1:ℝ)<(8:ℝ)))
  have hEven:∫ x : ℝ in Iic 0,f x=∫ x : ℝ in Ioi 0,f x:=by
    calc
      _=∫ x : ℝ in Ioi 0,f (-x):=by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
      _=_:=by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have h:(-x)^8=x^8:=by ring
        simp [f,h]
  have hfull:∫ x : ℝ, f x=2*(∫ x : ℝ in Ioi 0,f x):=by
    rw [←integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hf,compl_Ioi,hEven]
    ring
  have hHalf:∫ x : ℝ in Ioi 0,f x=
      b^(-(8+1)/2:ℝ)*(1/2)*Real.Gamma (9/2):=by
    have hh:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=8) (by norm_num) (by norm_num) hb
    rw [show (8+1:ℝ)/2=9/2 by norm_num] at hh
    simpa [f,Real.rpow_natCast] using hh
  change ∫ x : ℝ, f x=_
  rw [hfull,hHalf,actualOldGammaNineHalf432,Real.Gamma_one_half_eq,Real.sqrt_div Real.pi_pos.le]
  rw [show (-(8+1)/2:ℝ)=(-4:ℝ)+(-1/2) by norm_num,Real.rpow_add hb,
    Real.rpow_neg hb.le]
  have hh:b^(-1/2:ℝ)=(Real.sqrt b)⁻¹:=by
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hb.le,←Real.sqrt_eq_rpow]
  rw [hh]
  have h4:b^(4:ℝ)=b^4:=by norm_num
  rw [h4]
  field_simp [hb.ne', (Real.sqrt_pos.2 hb).ne'] <;> ring

theorem actualOldPositiveGaussianEighthNormalized432(v:ℝ)(hv:0<v):
    (∫ x : ℝ, x^8*Real.exp (-(2*v)⁻¹*x^2)/Real.sqrt (Real.pi/(2*v)⁻¹))=105*v^4:=by
  have hb:0<(2*v)⁻¹:=by positivity
  rw [integral_div,actualOldPositiveGaussianEighthIntegral432 _ hb]
  have h:Real.sqrt (Real.pi/(2*v)⁻¹)≠0:=by positivity
  field_simp [h,hv.ne']
  ring

end
end Step17Source.Occupied.Marked
